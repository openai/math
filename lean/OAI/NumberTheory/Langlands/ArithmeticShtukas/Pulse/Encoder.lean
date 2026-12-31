module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Bin.Box
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Recipe
import OAI.NumberTheory.Langlands.FinLaw.EntropyPi
import OAI.NumberTheory.Langlands.FinLaw.Integer

/-!
# Cyclic recoding
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab LatticeModifications Compression

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Geo finiteKit}
variable {M A : Lab finiteKit} {Λ : Period ι}
variable {Q : Lab finiteKit} {L R S η : ℝ}

open FinLaw

def Scant (ι : Type) [Fintype ι] (L S η : ℝ) : Prop :=
  4 * √(Fintype.card ι * (9 * (S/L) ^ (2/3 : ℝ))) ≤ η

open Filter Topology in
lemma scant_large (ι : Type) [Fintype ι] (S : ℝ) (he : 0 < η) : ∀ᶠ L in atTop, Scant ι L S η := by
  have h := (((tendsto_const_nhds.div_atTop (a := S) tendsto_id).rpow_const
    (Or.inr (by norm_num : (0:ℝ) ≤ 2/3))).const_mul 9)
  have k := (h.const_mul (Fintype.card ι : ℝ)).sqrt.const_mul 4
  rw [Real.zero_rpow (by norm_num : (2/3 : ℝ) ≠ 0),mul_zero,mul_zero,Real.sqrt_zero,mul_zero] at k
  exact k.eventually (ge_mem_nhds he)

namespace Bin
variable (B : Bin Λ L) [IsML Λ.ml]

lemma small (h : Scant ι L S η)
    {X I Z : Type} [Finite X] [Nonempty X] [Finite I] [Nonempty I]
    (e : X × B.points ≃ I) (g : (ι → ℤ) → Z) (f : X → Λ.rat)
    (bound : ∀ x, ‖Λ.phys (f x)‖ ≤ S)
    {carry : I → Z} (law : ∀ x y, carry (e (x,y)) = g (B.carry (f x) y)) :
    4 * √((unif I).entropy carry) ≤ η := by
  refine le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)) h
  rw [← map_unif_equiv e, entropy_map, show (fun i => carry (e i)) =
    (fun i => g (B.carry (f i.1) i.2)) from funext fun i => law ..]
  apply (entropy_comp_le (unif (X × B.points)) (fun i => B.carry (f i.1) i.2) g).trans
  apply (entropy_joint_le (α := fun _ : ι => ℤ) (unif (X × B.points)) (fun j i => B.carry (f i.1) i.2 j)).trans
  rw [← Finset.card_univ,← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro j _
  apply entropy_int_le_pow
  rw [unif_prod, expect_prod]
  apply expect_le
  intro x _
  rw [B.expect_carry (f x) j,le_div_iff₀' B.pos,← Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) B.pos.le).trans ((B.lower _).trans (bound _))

lemma wrap (h : Scant ι L R η) (z : Watch Λ A) : (z.join B.watch).Wrap R η := by
  intro W w hw
  let e : (A × W) × B.points ≃ (A × B.points) × W :=
    ⟨fun ((a,b),p) => ((a,p),b), fun ((a,p),b) => ((a,b),p), fun _ => rfl,fun _ => rfl⟩
  let inc (i : A × W) := w.read i.2
  let f := e.symm.trans ((Equiv.prodCongrRight fun i => B.shift (inc i)).trans e)
  refine ⟨wire f,B.small h e B.back inc (fun i => hw i.2) ?_⟩
  intro i p
  change z.read i.1 + p.1 + inc i - (z.read i.1 + (inc i + p.1 - _)) = _
  abel

lemma turn (h : Scant ι L S η)
    {J : ML ι Unit} {q : Q → GG ι} (rep : Transversal Λ.ml J q)
    (bd : ∀ i, ‖(q i).1‖ ≤ R)
    (z : Watch Λ A)
    (inc : M → A → GG ι) (mem : ∀ m a, inc m a ∈ J)
    (bound : ∀ m a, R + ‖(inc m a).1‖ + R ≤ S) :
    let r := radio (z.join B.watch) q
    ∃ f : M → Equiv.Perm ((A × B.points) × Q),
      4 * √((unif (M × ((A × B.points) × Q))).entropy
        (fun i => r i.2 + inc i.1 i.2.1.1 - r (f i.1 i.2))) ≤ η := by
  intro r
  let g m a := (rep.add (mem m a)).equiv rep
  let δ m a b := q b + inc m a - q (g m a b)
  let d m a b : Λ.rat := Λ.coords ⟨δ m a b, ((rep.add (mem m a)).equiv_spec rep b).symm.mem⟩
  have exact' m a b : stamp Λ (d m a b) = δ m a b :=
    congrArg Subtype.val (Λ.coords.symm_apply_apply _)
  have small m a b : ‖Λ.phys (d m a b)‖ ≤ S := by
    rw [show Λ.phys (d m a b) = (stamp Λ (d m a b)).1 from rfl, exact']
    exact (norm_sub_le ((q b).1 + (inc m a).1) _).trans ((add_le_add
      ((norm_add_le ..).trans (add_le_add (bd b) le_rfl)) (bd _)).trans (bound m a))
  let h' : (A × B.points) × Q ≃ A × Q × B.points :=
    ⟨fun ((a,p),b) => (a,b,p), fun (a,b,p) => ((a,p),b),fun _ => rfl, fun _ => rfl⟩
  let e : (M × A × Q) × B.points ≃ M × ((A × B.points) × Q) :=
    ⟨fun ((m,a,b),p) => (m,(a,p),b), fun (m,(a,p),b) => ((m,a,b),p),fun _ => rfl,fun _ => rfl⟩
  refine ⟨fun m => h'.trans ((Equiv.prodCongrRight fun a =>
    Equiv.prodShear (g m a) (fun b => B.shift (d m a b))).trans h'.symm),
    B.small h e (stamp Λ ∘ B.back) (fun i => d i.1 i.2.1 i.2.2) (fun _ => small ..) ?_⟩
  rintro ⟨m,a,b⟩ p
  change stamp Λ (z.read a + p) + q b + inc m a -
    (stamp Λ (z.read a + (d m a b + p - B.back _)) + q (g m a b)) = stamp Λ (B.back _)
  rw [map_add,map_add,map_sub,map_add,exact']
  unfold δ
  abel

end Bin

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

/-!
## Building the encoder
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab LatticeModifications Compression

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Geo finiteKit}
variable {M A : Lab finiteKit} {Λ : Period ι}

variable {Q : Lab finiteKit}
variable {R L δ T ρ : ℝ} {m : Msg ι Unit M} {j : Bow ι}

omit [DecidableEq ι] in
lemma NearStrain.spectate {σ : V ι} {f g : A → GG ι} (h : NearStrain σ f g δ)
    (l r : A → GG ι) :
    NearStrain σ (fun i => l i + (f i + r i)) (fun i => l i + (g i + r i)) δ := by
  simpa using (NearStrain.refl σ l).plus (h.plus (.refl _ r))

lemma Bin.certify [DiagramAPI] [IsML Λ.ml] (B : Bin Λ L)
    (hm : m.Valid) {P : Pasture m.σ} (k : P.Ready δ) (sup : P.b.Supports m.smooth)
    (bound : ∀ i b c, ‖m.σ‖ + (‖(m.m i + j.v.s b).1‖ + R) + ‖(P.noise c).1‖ ≤ T)
    (small : Scant ι L (R + T + R) ρ)
    {q : Q → GG ι} (rep : Transversal Λ.ml P.field q) (bd : ∀ i, ‖(q i).1‖ ≤ R)
    (z : Watch Λ A) (v : A → GG ι) (bv : ∀ i, ‖(v i).1‖ ≤ R)
    (p : Piece ((A.prod B.label).prod Q) j.u.A)
    (near : NearStrain m.σ (j.u.s ∘ p)
      (fun i => radio (z.join B.watch) q i + v i.1.1) δ) :
    ∃ r, Encoded m j (z.join B.watch) r (tug ι (δ+δ) + sleeve ι δ + ρ) := by
  let s := rack m P j.v (A.prod B.label) Q
  let g i b a := m.m i + j.v.s b + v a
  let inc (i : s.ctl) a := P.chop (g i.1.2 i.2 a) + P.noise i.1.1
  obtain ⟨f,hf⟩ := B.turn small rep bd z inc
    (fun i a => add_mem (k.chopped _) (P.noise_mem _)) (by
      rintro ⟨⟨c,i⟩,b⟩ a
      gcongr
      apply le_trans _ (bound i b c)
      exact (norm_add_le (P.chop (g i b a)).1 _).trans (add_le_add ((k.norm_chop _).trans
        (add_le_add le_rfl ((norm_add_le (m.m i + j.v.s b).1 (v a).1).trans
          (add_le_add le_rfl (bv a))))) le_rfl))
  let msg := (j.msg m).pull (Braid.side p (.all _)).y
  let t := radio (z.join B.watch) q
  let n : Msg ι Unit s.braid.Y := { msg with
    m := fun i => t i.2.1 + P.chop (g i.1 i.2.2 i.2.1.1.1) }
  have hit : P.Hit n :=
    ⟨rfl,(supports_pull _).mpr ((supports_pull _).mpr sup),
      fun i => add_mem (add_mem (rep.le (stamp_mem _)) (rep.mem _)) (k.chopped _)⟩
  refine ⟨_,DiagramAPI.encode hm j k hit p ⟨rfl,rfl,?_⟩ _ rep f ?_⟩
  · let u : Piece s.braid.Y s.U := (Piece.fst ..).comp (.snd ..)
    refine ((near.pick u).spectate (fun i => m.m i.1) (fun i => j.v.s i.2.2)).trans
      (.of_forall ?_)
    rintro ⟨i,x,b⟩
    change strain m.σ (t x + P.chop (g i b x.1.1))
      (m.m i + (t x + v x.1.1 + j.v.s b)) ≤ δ
    rw [show m.m i + _ = t x + g i b x.1.1 by unfold g; abel]
    apply (strain_add ..).trans
    rw [strain_self,zero_add]
    exact k.cost _
  · rw [show P.mix j.v n = fun i => t i.2 + inc i.1 i.2.1.1 from
      funext fun i => add_assoc (t _) _ _]
    exact hf

lemma Bin.peel [IsML Λ.ml] (B : Bin Λ L)
    (net : Λ.Net R) {g : Watch Λ A} (bg : g.Bound R)
    {q : Q → GG ι} (bd : ∀ i, ‖(q i).1‖ ≤ R)
    {u : Twine ι} {σ : V ι}
    (wide : u.Broad σ (R + 3 * L + R) δ T) :
    ∃ (A : Lab finiteKit) (z : Watch Λ A) (v : A → GG ι)
      (p : Piece ((A.prod B.label).prod Q) u.A),
      g.Grows z ∧ z.Bound (R+(R+T)) ∧ (∀ i, ‖(v i).1‖ ≤ R) ∧
      NearStrain σ (u.s ∘ p) (fun i => radio (z.join B.watch) q i + v i.1.1) δ := by
  obtain ⟨r,p,br,h⟩ := wide ⟨_,radio (g.join B.watch) q⟩ (fun i =>
    (norm_add_le ((g.join B.watch).phys i.1) (q i.2).1).trans
      (add_le_add ((bg.join B.bound) _) (bd _)))
  choose d mem near using fun i => net (r.s i).1
  let w : Watch Λ r.A := ⟨fun i => ⟨d i,mem i⟩⟩
  have bw : w.Bound (R+T) := fun i => (dist_zero_right (w.phys i)).symm.trans_le <|
    (dist_triangle _ (r.s i).1 _).trans (add_le_add ((dist_comm ..).trans_le (near i))
      (by simpa using br i))
  let z := g.join w
  let v (a : A × r.A) := r.s a.2 - stamp Λ (w.read a.2)
  have bv i : ‖(v i).1‖ ≤ R :=
    (dist_eq_norm ..).symm.trans_le (near i.2)
  let e : (((A × r.A) × B.label) × Q) ≃ ((A × B.label) × Q) × r.A :=
    ⟨fun (((a,b),p),q) => (((a,p),q),b), fun (((a,p),q),b) => (((a,b),p),q),
      fun _ => rfl, fun _ => rfl⟩
  refine ⟨_,z,v,⟨p.rest,(wire e).trans p.coord⟩,g.grows_join _,bg.join bw,bv,?_⟩
  have eq (i) : radio (z.join B.watch) q i + v i.1.1 =
      radio (g.join B.watch) q (e i).1 + r.s (e i).2 := by
    obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := i
    change stamp Λ (g.read a + w.read b + B.watch.read c) + q d +
      (r.s b - stamp Λ (w.read b)) =
      stamp Λ (g.read a + B.watch.read c) + q d + r.s b
    rw [map_add,map_add,map_add]
    abel
  rw [funext eq]
  exact h.equiv e

open Filter Topology

lemma choose_δ (ι : Type) {η : ℝ} (he : 0 < η) :
    ∃ δ > 0, δ ≤ 1/2 ∧ tug ι (δ+δ) + sleeve ι δ + η/2 ≤ η := by
  have h : Continuous (fun δ => tug ι (δ+δ) + sleeve ι δ + η/2) := by
    unfold tug sleeve
    fun_prop (disch := positivity)
  apply Eventually.exists (f := 𝓝[>] (0 : ℝ))
  refine Eventually.and self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
    ((eventually_le_nhds (by norm_num : (0:ℝ) < 1/2)).and ?_))
  exact h.continuousAt.eventually (ge_mem_nhds (by norm_num [tug,sleeve]; linarith))

theorem encoderAPI [DiagramAPI] : EncoderAPI where
  build {ι} _ _ W _ {m} hm v {R η} _ he := by
    obtain ⟨δ,hd,half,small⟩ := choose_δ ι he
    obtain ⟨C,_,ps⟩ := pastures hm hd half
    obtain ⟨D,bd⟩ := (Set.finite_range
      (fun i : _ × _ => ‖(m.m i.1 + v.s i.2).1‖)).bddAbove
    let T := ‖m.σ‖ + (D+R) + C
    obtain ⟨L,hL,big,sc,sw⟩ := ((eventually_gt_atTop 0).and
      ((eventually_ge_atTop (Fintype.card ι * R)).and
      ((scant_large ι (R + T + R) (half_pos he)).and (scant_large ι R he)))).exists
    obtain ⟨u,S,_,wide⟩ := Twine.exists_broad W hm (R + 3 * L + R) hd
    refine ⟨u,R+(R+S)+3*L,?_⟩
    intro Λ ml net A g bg
    obtain ⟨P,k,sup,le,no⟩ := ps _ ml
    obtain ⟨B⟩ := Bin.exists_bin net big hL
    obtain ⟨Q,q,rep,b⟩ := k.small_reps ml le fun x => by
      obtain ⟨d,mem,h⟩ := net x
      exact ⟨_, stamp_mem ⟨d,mem⟩,h⟩
    obtain ⟨_,z,s,p,t,a,r,h⟩ := B.peel net bg b wide
    obtain ⟨_,h⟩ := B.certify (j := ⟨u,v⟩) hm k sup
      (fun i j c => add_le_add (add_le_add le_rfl (add_le_add (bd ⟨(i,j),rfl⟩) le_rfl)) (no c))
      sc rep b z s r p h
    exact ⟨_,_,_,a.join B.bound,t.trans (z.grows_join _),B.wrap sw z,h.mono small⟩
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
