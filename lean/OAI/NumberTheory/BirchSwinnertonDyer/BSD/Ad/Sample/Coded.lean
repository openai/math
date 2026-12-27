module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.PPVolume
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sample.Scenes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Conv.Dial

/-!
# PP codes
-/

@[expose] public section
noncomputable section

/-!
## Pairing presentations of lattice terms

Over slots A+B and A+C, outputs first A in each. Direct sum /
shear / reorder
`(x,b,y,c) ↦ (y,x+y,b,c)` to present a meet; forgetting y
presents a join; grade formula for their volumes.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Ad.Sample

open scoped Classical

open H.Row Mat Program

namespace Pairing

variable {e : Env} {A B C D : Slot}

def out (x : Program e (A+B)) : Program e A := x.pull (inl _ _ _)

def shuffle (A B C : Slot) :
    Reindex ((A+B)+(A+C)) (A+(A+(B+C))) :=
  fun _ => {
    toFun
      | .inl (.inl x) => .inr (.inl x)
      | .inl (.inr b) => .inr (.inr (.inl b))
      | .inr (.inl y) => .inl y
      | .inr (.inr c) => .inr (.inr (.inr c))
    invFun
      | .inl y => .inr (.inl y)
      | .inr (.inl x) => .inl (.inl x)
      | .inr (.inr (.inl b)) => .inl (.inr b)
      | .inr (.inr (.inr c)) => .inr (.inr c)
    left_inv := by rintro ((_|_)|(_|_)) <;> rfl
    right_inv := by rintro (_|(_|(_|_))) <;> rfl
  }

def shear (A B C : Slot) := BasisChange.shear (inl A B ℂ ◆ fst A C ℂ)

variable (x : Program e (A+B)) (y : Program e (A+C))

def meet := push ((shuffle A B C).mat ℂ) ((x.sum y).push (shear A B C).mat)
def join := (meet x y).push (snd _ _ _)

private theorem sparse (u v : Op A D) :
    (shuffle A B C).symm.mat ℂ ◆ rows u (inl _ _ _ ◆ v) =
    rows (inl _ _ _ ◆ v) (inl _ _ _ ◆ u) := by
  have spr {B} (v : Op A D) : inl A B ℂ ◆ v = rows v 0 := by
    rw [rows_eq]; simp
  rw [spr,spr,spr]
  refine Mat.ext fun i a d => ?_
  simp only [mm_apply,Reindex.mat_mm_apply,Reindex.symm_apply,Equiv.symm_symm]
  rcases a with ((_ | _) | (_ | _)) <;> rfl

theorem both (w : PProbe e) (u v : Op A w.out) :
    rows u (inl _ _ _ ◆ v) ∈ meet x y w ↔
      v - u ∈ out x w ∧ u ∈ out y w := by
  unfold meet out
  rw [← BasisChange.perm_mat, push_change _ (.perm (shuffle A B C)), push_change _ (shear A B C)]
  rw [mem_pull, BasisChange.perm_inv, sparse]
  simp [shear, sub_eq_add_neg]

theorem out_meet : out (meet x y) = out x ⊓ out y := by
  refine Program.ext _ _ fun w u => ?_
  simpa [out,rows_eq] using both x y w u 0

theorem out_join : out (join x y) = out x ⊔ out y := by
  refine Program.ext _ _ fun w v => ?_
  rw [mem_sup, out, join, mem_pull, mem_push]
  constructor
  · rintro ⟨z, hz, hzv⟩
    let u := fst _ _ _ ◆ z
    have k : rows u (inl _ _ _ ◆ v) = z := by apply ext_rows <;> simp [u,hzv]
    obtain ⟨a,b⟩ := (both x y w u v).mp (k.symm ▸ hz)
    exact ⟨_, a, _, b, sub_add_cancel ..⟩
  · rintro ⟨z,hz,u,hu,rfl⟩
    exact ⟨_, (both x y w u _).mpr ⟨by simpa, hu⟩, snd_rows ..⟩

variable {x y} {a : Gauge} (hx : x.PP a) (hy : y.PP a)
include hx hy

theorem pp_meet : (meet x y).PP a :=
  ((hx.sum hy).push (shear ..).surj).push (BasisChange.perm _).surj

theorem pp_join : (join x y).PP a := (pp_meet hx hy).push surj_snd

theorem v_meet : (meet x y).v a = x.v a + y.v a := by
  rw [meet, v_perm ((hx.sum hy).push (shear ..).surj),
    v_change (hx.sum hy), v_sum hx hy, shear, Place.jac_shear]
  simp

theorem v_join : (join x y).v a = x.v a + y.v a - (out x ⊓ out y).v a := by
  rw [← out_meet, ← v_meet hx hy, eq_sub_iff_add_eq, add_comm]
  exact OPair.inl.grade (pp_meet hx hy)

end Pairing
end BSD.Ad.Sample

/-!
## Laurent row coding

Codes use columns laid out on a common seed sheet times one
tag leg. The sheet arrangement across direct sums ensures our
arithmetic probes do not pay a dimension penalty growing with the
register size.
-/

namespace BSD.Ad.Sample

open Flat H _root_.Filter Filter Topology
open scoped Classical

open H.Row Mat

variable {p : Place} {A B C D : Slot} {ι : Type*} {F : Frame ι}

abbrev Family (p : Place) (A : Slot) := (d : Draw p) → Program d.ambient.env A

def tagged (S : p.Sheet A) (T : Slot) : p.Sheet (T*A) :=
  p.layers.prod (p.layers.root T) S

def Decodes (d : Draw p) (S : p.Sheet A) (G : Mat B A Poly) (x : Program d.ambient.env B) :=
  ∃ (f : Op B A) (h : f.Surj), (∀ᶠ i in p.u, f i = eval G d.g d.z i) ∧
    x = d.ambient.env.gen ⟨A, S, f, h⟩

/-- A family of programs is coded on the seed sheet with `n` tags at
height cost ≤ `r`, if it is represented by a single Laurent matrix
on this tagged sheet. -/
def Coded (F : Frame ι) (S : p.Sheet A) (x : Family p B) (n : ℕ) (r : ℝ) :=
  ∃ T, (∀ i, Shape.card T i = n) ∧
    ∃ G : Mat B (T*A) Poly, Affordable p F.K G r ∧
      ∀ d i, F.On d i → Decodes d (tagged S T) G (x d)

namespace Decodes

variable {d : Draw p} {S : p.Sheet A} {G : Mat B A Poly} {x : Program d.ambient.env B}

theorem tie (h : Decodes d S G x) {S' : p.Sheet C}
    (e : Reindex C A) (k : d.ambient.env.Tie S' S e) :
    Decodes d S' (G ◆ e.mat Poly) x := by
  obtain ⟨f,hf,g,rfl⟩ := h
  refine ⟨f ◆ e.mat ℂ, hf.mm (BasisChange.perm e).surj, ?_, le_antisymm ?_ ?_⟩
  · filter_upwards [g] with i hi using by simp [hi]
  · rw [Env.gen_le, Layers.Gen.below_iff]
    exact ⟨_, k.1, show f = (f ◆ e.mat ℂ) ◆ e.symm.mat ℂ by simp⟩
  · rw [Env.gen_le, Layers.Gen.below_iff]
    exact ⟨_, k.2, rfl⟩

theorem sum (h : Decodes d S G x) {T : p.Sheet C} {H : Mat D C Poly}
    {y : Program d.ambient.env D} (k : Decodes d T H y) :
    Decodes d (S.sum T) (G.bidi H) (x.sum y) := by
  obtain ⟨f,hf,g,rfl⟩ := h
  obtain ⟨f',hf',g',rfl⟩ := k
  refine ⟨_, hf.bidi hf', ?_, Env.sum_gen ..⟩
  filter_upwards [g,g'] with i hi hi' using by simp [bidi_apply,hi,hi']

theorem push (h : Decodes d S G x) {f : Op C B} {L : Mat C B Poly}
    (hf : f.Surj) (hl : ∀ᶠ i in p.u, f i = eval L d.g d.z i) :
    Decodes d S (L ◆ G) (x.push f) := by
  obtain ⟨_,hs,g,rfl⟩ := h
  refine ⟨_, hf.mm hs, ?_, Env.push_gen _ _ hf⟩
  filter_upwards [g,hl] with i hi li using by simp [hi,li]

end Decodes

private theorem tie (e : Env) (Z : e.Layer C) :
    e.Tie (e.prod (e.root (A+B)) Z)
      (e.sum (e.prod (e.root A) Z) (e.prod (e.root B) Z)) (Conv.rot A B C) := by
  let h := e.law.layers
  constructor
  · have p := h.cols (h.kron (e.law.root_link (Place.Cost.inl (A:=A) (B:=B))) (h.one Z))
      (h.kron (e.law.root_link Place.Cost.inr) (h.one Z))
    rwa [Conv.cols_kron', cols_inl_inr, kron_one, one_mm] at p
  · have p := h.rows (h.kron (e.law.root_link (Place.Cost.fst (A:=A) (B:=B))) (h.one Z))
      (h.kron (e.law.root_link Place.Cost.snd) (h.one Z))
    rwa [← Conv.rows_kron, rows_fst_snd, kron_one, mm_one] at p

namespace Coded

variable {S : p.Sheet A} {x : Family p B} {n m : ℕ} {r s : ℝ}

theorem seed (F : Frame ι) (S : p.Sheet A) :
    Coded F S (fun d => d.ambient.env.gen S.gen) 1 0 := by
  let e := Reindex.unitL A
  refine ⟨1,fun _ => Fintype.card_unique,1 ◆ e.mat Poly,
    (Affordable.one.mm (.perm e)).mono (by simp),fun d i _ => ?_⟩
  refine Decodes.tie ?_ e (d.ambient.env.law.layers.unitL S)
  exact ⟨1,.one,by simp,rfl⟩

theorem mono (h : Coded F S x n r) (hrs : r ≤ s) : Coded F S x n s := by
  obtain ⟨T,t,G,g,k⟩ := h
  exact ⟨T,t,G,g.mono hrs,k⟩

theorem pp (h : Coded F S x n r) {d i} (hd : F.On d i) {a : Gauge}
    (hf : p.Fits a B) : (x d).PP a := by
  obtain ⟨_,_,_,_,k⟩ := h
  obtain ⟨_,_,_,e⟩ := k d i hd
  rw [e]
  exact .gen _ hf

theorem sum (h : Coded F S x n r) {y : Family p C} (k : Coded F S y m s) :
    Coded F S (fun d => (x d).sum (y d)) (n+m) (r+s) := by
  obtain ⟨U,u,_,a,f⟩ := h
  obtain ⟨V,v,_,b,g⟩ := k
  exact ⟨U+V,by simp [u,v],_, ((a.bidi b).mm (.perm _)).mono (by simp),
    fun d i hd => ((f d i hd).sum (g d i hd)).tie _ (tie _ _)⟩

theorem push (h : Coded F S x n r) (f : Draw p → Op C B)
    {L : Mat C B Poly} (a : Affordable p F.K L s) (k : ∀ d i, F.On d i →
      (f d).Surj ∧ ∀ᶠ j in p.u, f d j = eval L d.g d.z j) :
    Coded F S (fun d => (x d).push (f d)) n (s+r) := by
  obtain ⟨T,t,_,b,g⟩ := h
  exact ⟨T,t,_,a.mm b,fun d i hd => (g d i hd).push (k d i hd).1 (k d i hd).2⟩

theorem perm (h : Coded F S x n r) (e : Reindex B C) :
    Coded F S (fun d => (x d).push (e.mat ℂ)) n r :=
  (h.push _ (.perm e) (fun _ _ _ => ⟨(BasisChange.perm e).surj, by simp⟩)).mono (by simp)

variable {y : Family p (B+C)} {z : Family p (B+D)}

theorem snd (h : Coded F S y n r) :
    Coded F S (fun d => (y d).push (Mat.snd _ _ _)) n r :=
  (h.push _ .snd (fun _ _ _ => ⟨surj_snd, by simp⟩)).mono (by simp)

private theorem shear (x : Op A B) :
    (BasisChange.shear x).mat = 1 + inl _ _ _ ◆ x ◆ Mat.snd _ _ _ := by
  apply ext_rows <;> apply ext_cols <;> simp

theorem meet (h : Coded F S y n r) (k : Coded F S z m s) :
    Coded F S (fun d => Pairing.meet (y d) (z d)) (n+m) (1+(r+s)) := by
  apply perm
  let L := 1 + inl (B+C) (B+D) Poly ◆ (inl B C Poly ◆ fst B D Poly) ◆ Mat.snd (B+C) _ _
  have a : Affordable p F.K L 1 :=
    (Affordable.one.add (Affordable.inl.mm ((Affordable.inl.mm .fst).mm .snd))).mono (by simp)
  refine (h.sum k).push _ a (fun d i _ => ⟨BasisChange.surj _, ?_⟩)
  rw [Pairing.shear, shear]
  simp [L]

theorem join (h : Coded F S y n r) (k : Coded F S z m s) :
    Coded F S (fun d => Pairing.join (y d) (z d)) (n+m) (1+(r+s)) :=
  (h.meet k).snd

end Coded
end BSD.Ad.Sample

/-!
## Shifts by Laurent monomials
-/

namespace BSD.Ad.Sample

open Flat H _root_.Filter Filter Topology
open scoped Classical

open H.Row Mat

variable {p : Place} {ι : Type*} {F : Frame ι} {A B : Slot}

/-- Scalar of bounded relative norm produces no larger program. -/
private theorem scalar_mono {e : Env} (G : e.Gen A) {a b : ℕ → ℂ} (hb : ∀ i, b i ≠ 0)
    {C : ℝ} (h : ∀ i, ‖a i‖ ≤ C * ‖b i‖) :
    (e.gen G).push (a • (1 : Op A A)) ≤ (e.gen G).push (b • (1 : Op A A)) := by
  let r := a / b
  have hp : e.Pays (fun i => ‖r i‖) 0 :=
    (Place.Pays.const C).smaller (Eventually.of_forall fun i => by
      rw [show r i = a i / b i from rfl, norm_div]
      exact (div_le_iff₀ (norm_pos_iff.mpr (hb i))).mpr (h i))
  have le : (e.gen G).push (r • (1 : Op A A)) ≤ e.gen G := by
    rw [Env.sends]
    exact ⟨_, Program.scalar_link G.lay hp, by simp⟩
  have er : b * r = a := funext fun i => mul_div_cancel₀ _ (hb i)
  simpa only [Program.push_push, smul_mm, one_mm, smul_smul, er] using Program.push_mono (b • (1 : Op A A)) le

private theorem approx_coin (p : Place) (V : F.Valid) (t : ℝ) :
    ∃ j : ℕ → ℤ, ∀ i, ‖p.coin t i‖ ≤ F.ρ ^ j i ∧
      F.ρ ^ j i ≤ F.ρ⁻¹ * ‖p.coin t i‖ := by
  refine ⟨fun i => ⌊(t / p.lam i) / Real.log F.ρ⌋, fun i => ?_⟩
  have pos := F.radius
  have neg := Real.log_neg pos V.inside
  rw [Place.norm_coin, Place.budget]
  constructor
  · rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_zpow, Real.log_exp]
    exact (le_div_iff_of_neg neg).mp (Int.floor_le _)
  · rw [← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_zpow, Real.log_exp, Real.log_inv]
    linarith only [(div_lt_iff_of_neg neg).mp (Int.lt_floor_add_one ((t / p.lam i) / Real.log F.ρ))]

private theorem scalar_surj {a : ℕ → ℂ} (ha : ∀ i, a i ≠ 0) :
    (a • (1 : Op A A)).Surj := by
  have h : a * a⁻¹ = 1 := funext fun i => mul_inv_cancel₀ (ha i)
  exact ⟨a⁻¹ • 1, by rw [smul_mm,one_mm,smul_smul,h,one_smul]⟩

theorem Coded.slide {S : p.Sheet A} {x : Family p B} {n : ℕ} {r : ℝ}
    (h : Coded F S x n r) (V : F.Valid) (t : ℝ) :
    Coded F S (fun d => (x d).shift t) n r := by
  obtain ⟨j,hj⟩ := approx_coin p V t
  let L : Mat B B Poly := fun i => (LaurentPolynomial.T (j i) : Poly) • 1
  have hl : Affordable p F.K L 0 :=
    Eventually.of_forall fun _ => ⟨.score _, 0, .score _, by simp⟩
  obtain ⟨T,m,_,b,g⟩ := h
  refine ⟨T,m,_,(hl.mm b).mono (by simp), fun d i hd => ?_⟩
  let a : ℕ → ℂ := fun k => d.z k ^ j k
  have hz k : d.z k ≠ 0 := norm_pos_iff.mp ((hd.circle k).symm ▸ F.radius)
  have ha k : a k ≠ 0 := zpow_ne_zero _ (hz k)
  have na k : ‖a k‖ = F.ρ ^ j k := by simp [a, hd.circle]
  have e : (x d).shift t = (x d).push (a • (1 : Op B B)) := by
    obtain ⟨_,_,_,e⟩ := g d i hd
    rw [e,Program.shift,Place.lift_mat]
    refine le_antisymm (scalar_mono _ ha (C:=1) ?_)
      (scalar_mono _ (C:=F.ρ⁻¹) ?_ ?_)
    · intro k
      rw [one_mul, na]
      exact (hj k).1
    · intro k
      rw [← norm_pos_iff,Place.norm_coin]
      exact p.budget_pos ..
    · intro k; rw [na]; exact (hj k).2
  dsimp only
  rw [e]
  refine (g d i hd).push (scalar_surj ha) ?_
  refine Eventually.of_forall fun k => Matrix.ext fun u v => ?_
  by_cases hu : u = v <;> simp [hu,a,eval,L,ev_T _ (hz k)]

end BSD.Ad.Sample

end OAI.NumberTheory.BirchSwinnertonDyer
