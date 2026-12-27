module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Theta.Section
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilScheme

/-!
To express a product of translated theta values algebraically, we use
the two biextension laws to construct a diagonal frame at each translated
torsion point. In `Recipe.term` the scaling factors cancel, so the value
is independent of the auxiliary frame. `Recipe.regular` proves regularity,
and `Gauge.term_eval` recovers the complex theta values with their phases.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Theta

namespace Recipe

variable {R S U : Type} [CommRing R] [CommRing S] [CommRing U]
  {f : R →+* S} {g : R →+* U} {M : GS R} (P : Biext M M)
  {p m n : ℕ}

local notation "Q" => P.obj f

open Classical in
def hor (n : ℕ) (y x : M.pt f) : (Q).E :=
  if h : n • x = 0 then P.split (n := n) y ⟨x,h⟩ else (Q).h.zero x

def vert (n : ℕ) (y x : M.pt f) : (Q).E :=
  hor P.flip n y x

section

variable (y : M.pt f) {x : M.pt f}

@[simp] lemma fst_hor (hx : n • x = 0) : (Q).fst (hor P n y x) = n • y := by simp [hor,hx]
@[simp] lemma snd_hor (hx : n • x = 0) : (Q).snd (hor P n y x) = x := by simp [hor,hx]

@[simp] lemma fst_vert (hx : n • x = 0) : (Q).fst (vert P n y x) = x :=
  snd_hor P.flip y hx
@[simp] lemma snd_vert (hx : n • x = 0) : (Q).snd (vert P n y x) = n • y :=
  fst_hor P.flip y hx

lemma map_hor (i : S →+* U) (w : i.comp f = g) (hx : n • x = 0) :
    P.map i w (hor P n y x) = hor P n (M.map i w y) (M.map i w x) := by
  have h : n • M.map i w x = 0 := by rw [← map_nsmul,hx,map_zero]
  rw [hor,_root_.dite_eq_left hx,hor,_root_.dite_eq_left h]
  exact P.map_split ..

lemma map_vert (i : S →+* U) (w : i.comp f = g) (hx : n • x = 0) :
    P.map i w (vert P n y x) = vert P n (M.map i w y) (M.map i w x) :=
  map_hor P.flip y i w hx

end

lemma hor_bc [IsLocalRing U] {i : S →+* U} (n : ℕ) (y x : M.pt (i.comp f)) :
    hor (P.bc f) (f := i) n y x = hor P n y x := by
  by_cases h : n • x = 0
  · rw [hor,_root_.dite_eq_left h,hor,_root_.dite_eq_left h,(P.bc f).split_local]
    exact (P.split_eq ((P.bc f).fst_pick ..) ((P.bc f).snd_pick ..)).symm
  · rw [hor,_root_.dite_eq_right h,hor,_root_.dite_eq_right h]
    rfl

lemma vert_bc [IsLocalRing U] {i : S →+* U} (n : ℕ) (y x : M.pt (i.comp f)) :
    vert (P.bc f) (f := i) n y x = vert P n y x :=
  hor_bc P.flip n y x

def block (n a : ℕ) (y z : M.pt f) (b : (Q).E) :=
  (Q).h.add
    (hor P n y (n • y + a • z))
    ((Q).v.add
      (vert P n y (a • z))
      ((Q).h.mul a ((Q).v.mul a b)))

lemma block_bc [IsLocalRing U] {i : S →+* U} (n a : ℕ)
    (y z : M.pt (i.comp f)) (b : (P.obj (i.comp f)).E) :
    block (P.bc f) (f := i) n a y z b = block P n a y z b := by
  rw [block, hor_bc,vert_bc]; rfl

lemma annihilation {B : Type*} [AddCommGroup B] {y z : B} (hy : m^2 • y = 0)
    (hz : p • z = 0) (a : ℕ) :
    (p*m) • ((p*m) • y + a • z) = 0 ∧ (p*m) • (a • z) = 0 := by
  have hv : (p*m) • (a • z) = 0 := by
    rw [mul_comm, mul_smul, smul_comm p,hz]; simp
  refine ⟨?_,hv⟩
  rw [smul_add,hv, add_zero, ← mul_smul,← sq,mul_pow,mul_smul,hy,smul_zero]

section

variable (a : ℕ) {y z : M.pt f} {b : (P.obj f).E}
  (hy : m^2 • y = 0) (hz : p • z = 0)
  (fb : (P.obj f).fst b = z) (sb : (P.obj f).snd b = z)

include hy hz fb sb

lemma diagonal :
    (Q).fst (block P (p*m) a y z b) = (Q).snd (block P (p*m) a y z b) := by
  obtain ⟨hu,hv⟩ := annihilation hy hz a
  simp (maxDischargeDepth := 8) [block,hu,hv,fb,sb]

lemma map_block (i : S →+* U) (w : i.comp f = g) :
    P.map i w (block P (p*m) a y z b) =
      block P (p*m) a (M.map i w y) (M.map i w z) (P.map i w b) := by
  obtain ⟨hu,hv⟩ := annihilation hy hz a
  simp (maxDischargeDepth := 8) [block,P.map_h,P.map_v,map_hor,map_vert,hu,hv,fb,sb]

lemma block_smul (r : Sˣ) :
    block P (p*m) a y z (r • b) = r^(a^2) • block P (p*m) a y z b := by
  obtain ⟨hu,hv⟩ := annihilation hy hz a
  simp (maxDischargeDepth := 8)
    [block, ← (Q).smul_h_right, ← (Q).smul_v_right,hu,hv,fb,sb,sq,pow_mul]

end

def wt (p : ℕ) (b : (Q).E) : Sˣ :=
  (Q).ratio ((Q).v.mul p b) ((Q).v.zero ((Q).fst b))

lemma wt_smul {b : (Q).E} (hb : p • (Q).snd b = 0) (r : Sˣ) :
    wt P p (r • b) = r^p * wt P p b := by
  symm
  apply (Q).eq_ratio
  simp [wt,mul_smul,hb]

lemma map_wt {b : (Q).E} (hb : p • (Q).snd b = 0) (i : S →+* U) (w : i.comp f = g) :
    i (wt P p b) = wt P p (P.map i w b) := by
  have : Units.map i.toMonoidHom (wt P p b) = wt P p (P.map i w b) := by
    rw [wt,P.map_ratio i w (by simp) (by simp [hb])]; simp [wt]
  exact congrArg Units.val this

variable (s : (diag P).Section)

def size (a : Fin 3 → ℕ) : ℕ := ∑ j, (a j)^2

def value (p m : ℕ) (a : Fin 3 → ℕ) (y : Fin 3 → M.pt f) (z : M.pt f) (b : (Q).E) : S :=
  (wt P p b : S)^(size a/p) * ∏ j, ev P s (block P (p*m) (a j) (y j) z b)

def term [IsLocalRing S] (p m : ℕ) (a : Fin 3 → ℕ)
    (y : Fin 3 → M.pt f) (z : M.pt f) : S :=
  value P s p m a y z (P.pick z z)

lemma value_bc [IsLocalRing U] {i : S →+* U} (p m) (a)
    (y : Fin 3 → M.pt (i.comp f)) (z : M.pt (i.comp f)) (b : (P.obj (i.comp f)).E) :
    value (P.bc f) (s.bc f) (f := i) p m a y z b = value P s p m a y z b := by
  simp only [value,ev_bc,block_bc]; rfl

variable {a : Fin 3 → ℕ} (ha : p ∣ size a)

section

variable {y : Fin 3 → M.pt f} {z : M.pt f}
  (hy : m^2 • y = 0) (hz : p • z = 0)

include hy hz

section

variable {b : (P.obj f).E} (fb : (P.obj f).fst b = z) (sb : (P.obj f).snd b = z)

include fb sb

lemma map_value (i : S →+* U) (w : i.comp f = g) :
    i (value P s p m a y z b) =
      value P s p m a (M.map i w ∘ y) (M.map i w z) (P.map i w b) := by
  rw [value,map_mul,map_pow,map_prod,map_wt P (by rw [sb,hz]) i w,value]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have h : m^2 • y j = 0 := congrFun hy j
  rw [ev_map P _ i w (diagonal P _ h hz fb sb), map_block P _ h hz fb sb]
  rfl

include ha

lemma value_eq {c : (Q).E} (fc : (Q).fst c = z) (sc : (Q).snd c = z) :
    value P s p m a y z b = value P s p m a y z c := by
  obtain ⟨r,rfl⟩ := ((Q).torsor (fc.trans fb.symm) (sc.trans sb.symm)).exists
  have eq (j) :
      ev P s (block P (p*m) (a j) (y j) z (r • b)) =
      (↑(r⁻¹) : S)^(a j^2) * ev P s (block P (p*m) (a j) (y j) z b) := by
    have h : m^2 • y j = 0 := congrFun hy j
    rw [block_smul P _ h hz fb sb, ev_smul P _ _ (diagonal P _ h hz fb sb),
        ← inv_pow,Units.val_pow_eq_pow_val]
  rw [value,value,wt_smul P (by rw [sb,hz])]
  simp_rw [eq]
  rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,Units.val_mul,
    Units.val_pow_eq_pow_val,mul_pow, ← pow_mul,Nat.mul_div_cancel' ha,
    mul_mul_mul_comm ((↑r : S)^_), ← size, ← mul_pow, Units.mul_inv,one_pow,one_mul]

lemma term_eq [IsLocalRing S] :
    term P s p m a y z = value P s p m a y z b :=
  value_eq P s ha hy hz (by simp) (by simp) fb sb

end

include ha

lemma map_term [IsLocalRing S] [IsLocalRing U] (i : S →+* U) (w : i.comp f = g) :
    i (term P s p m a y z) =
      term P s p m a (M.map i w ∘ y) (M.map i w z) := by
  rw [term,map_value P s hy hz (by simp) (by simp) i w]
  symm
  apply term_eq P s ha _ _ (by simp) (by simp)
  · funext j
    have : m^2 • y j = 0 := congrFun hy j
    simp [← map_nsmul,this]
  · rw [← map_nsmul,hz,map_zero]

end

lemma term_bc [IsLocalRing U] {i : S →+* U}
    (p m a) (y : Fin 3 → M.pt (i.comp f)) (z : M.pt (i.comp f)) :
    term (P.bc f) (s.bc f) (f := i) p m a y z = term P s p m a y z := by
  rw [term,value_bc]
  rfl

include ha

lemma regular {B : Type} [CommRing B] {r : R →+* B}
    {y : Fin 3 → M.pt r} (hy : m^2 • y = 0) :
    let T := ((M.bc r).tors p).space
    ∃ F : T.Func, ∀ {S : Type} [CommRing S] [IsLocalRing S] (f : B →+* S) (z : T.pt f),
      T.eval z F = term P s (f := f.comp r) p m a (M.map f rfl ∘ y) z.val := by
  intro T
  let Y {S : Type} [CommRing S] (f : B →+* S) : Fin 3 → M.pt (f.comp r) := M.map f rfl ∘ y
  have hY {S : Type} [CommRing S] (f : B →+* S) : m^2 • Y f = 0 := by
    funext j
    have : m^2 • y j = 0 := congrFun hy j
    simp [Y,← map_nsmul,this]
  let G : T.PartialGraph (GS.Ga B).space :=
    { rel := fun f z t ↦ ∃ b,
        (P.obj (f.comp r)).fst b = z.val ∧ (P.obj (f.comp r)).snd b = z.val ∧
        t = value P s p m a (Y f) z.val b
      uniq := by
        rintro S _ f z t t' ⟨b,b₁,b₂,rfl⟩ ⟨c,c₁,c₂,rfl⟩
        exact value_eq P s ha (hY f) z.2 b₁ b₂ c₁ c₂
      map := by
        rintro S U _ _ f g i rfl z t ⟨b,b₁,b₂,rfl⟩
        refine ⟨P.map i rfl b, by rw [P.fst_map,b₁]; rfl, by rw [P.snd_map,b₂]; rfl, ?_⟩
        have eq : Y (i.comp f) = M.map i rfl ∘ Y f :=
          funext fun _ ↦ (M.map_map f rfl i rfl _).symm
        rw [eq]
        exact map_value P s (hY f) z.2 b₁ b₂ i rfl
      cover := by
        intro S _ f z
        obtain ⟨_,_,i,hi,b,hb⟩ := P.proj_fpqcEpi (f := f.comp r) (z.val,z.val)
        exact ⟨_,_,i,hi,_,b,congrArg Prod.fst hb,congrArg Prod.snd hb,rfl⟩ }
  refine ⟨T.mkFunc (fun z ↦ G.hom.app _ z) (fun i w z ↦ G.hom.naturality i w z), ?_⟩
  intro S _ _ f z
  rw [Sch.eval_mkFunc]
  apply G.hom_app
  exact ⟨P.pick _ _, by simp, by simp,rfl⟩

end Recipe

open Filter Topology
open scoped Analytic

variable {A : AV ℚ} {P : Biext A.toGS A.toGS}

local notation "Q" => P.obj (algebraMap ℚ ℂ)
local notation "D" => A.LieOver ℂ
local notation "e" => A.expOver ℂ

namespace Gauge

open Recipe
variable (G : Gauge P)

lemma hor_eval {n : ℕ} (y x) (hx : e (n • x) = 0) :
    hor P n (e y) (e x) = G.h (n • y) x := by
  have hx' : n • e x = 0 := (map_nsmul e n x).symm.trans hx
  rw [hor,_root_.dite_eq_left hx', P.split_eq (G.fst_h y x) (G.snd_h ..),
    FrameGrid.splitFrame,← G.h_smul,← G.smul_h,G.right_period _ _ hx]
  simp

lemma vert_eval {n : ℕ} (y x) (hx : e (n • x) = 0) :
    vert P n (e y) (e x) = (G.c x (n • y))⁻¹ • G.h x (n • y) := by
  have hx' : n • e x = 0 := (map_nsmul e n x).symm.trans hx
  rw [vert,hor,_root_.dite_eq_left hx', P.flip.split_eq (a := G.h x y)
    (G.snd_h x y) (G.fst_h x y)]
  rw [G.smul_h]
  apply (P.flip.obj _).splitFrame_eq
  change (Q).h.mul _ _ = _ • (Q).h.zero ((Q).snd _)
  rw [← G.h_smul,G.left_period _ _ hx,G.snd_h,G.c_smul]

variable (s : (diag P).Section)

lemma block_eval (p m a : ℕ) (y z) (hy : m^2 • e y = 0) (hz : p • e z = 0) :
    ev P s (block P (p*m) a (e y) (e z) (G.h z z)) =
      G.c (a • z) ((p*m) • y) * G.theta s ((p*m) • y + a • z) := by
  let x := (p*m) • y
  let w := a • z
  obtain ⟨hu,hv⟩ := annihilation hy hz a
  have hu' : e ((p*m) • (x+w)) = 0 := by simpa [x,w] using hu
  have hv' : e ((p*m) • w) = 0 := by simpa [w]
  rw [block, ← map_nsmul, ← map_nsmul, ← map_add,
    G.hor_eval _ _ hu',G.vert_eval _ _ hv',← G.smul_h,← G.h_smul]
  change ev P s ((Q).h.add (G.h x (x+w)) ((Q).v.add (_ • G.h w x) (G.h w w))) = _
  rw [← (Q).smul_v _ (by simp), ← G.add_h, ← (Q).smul_h_right _ (by simp), ← G.h_add,
    ev_smul P _ _ (by simp),inv_inv]
  rfl

lemma term_eval (p m : ℕ) (a) (ha : p ∣ size a)
    (y : Fin 3 → D) (z) (hy : m^2 • (e ∘ y) = 0) (hz : p • e z = 0) :
    term P s p m a (e ∘ y) (e z) =
      ∏ j, G.c (a j • z) ((p*m) • y j) * G.theta s ((p*m) • y j + a j • z) := by
  rw [term_eq P s ha hy hz (G.fst_h z z) (G.snd_h ..)]
  have : wt P p (G.h z z) = 1 := by
    rw [wt, ← G.smul_h, G.right_period _ _ (by rw [map_nsmul,hz])]
    simp
  rw [value,this,Units.val_one,one_pow,one_mul]
  exact Finset.prod_congr rfl fun j _ ↦ G.block_eval s _ _ _ _ _ (congrFun hy j) hz

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Theta.Gauge
