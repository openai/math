module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ScalarsPath
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Rail.Runway
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Cargo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.ScopeImpl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Duty
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.AlphaAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.AlphaShows
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic

/-!
# Arithmetic masks and chunk laws

Returning to path presentations; apply the scalar estimates and
provide chunks equipped with patch transfers.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

open Log _root_.CategoryTheory CategoryTheory P2 P3 P5.Lie Hol
variable {C : Context} (B : Bead C) (V : Primary) (p : Nat.Primes)
  {τ : ℕ} {I : Type}

abbrev twistHue (τ : ℕ) := B.thetaMat τ (.const _ Complex.I)

lemma theta_split (ht : Small τ) (φ) :
    B.thetaMat τ φ = B.daylight ht (φ.map Complex.re) +
      B.daylight ht (φ.map Complex.im) * B.twistHue τ := by
  rw [← B.thetaMat_real, ← B.thetaMat_real, twistHue, ← map_mul, ← map_add]
  congr 1
  ext γ : 1
  exact (Complex.re_add_im _).symm

lemma theta_weight (ht : Small τ) (φ : I → Sec ℂ) {w : I → ℝ}
    (h : ∀ i γ, ‖φ i γ‖ ≤ Real.exp (w i)) (u : I → ℝ) :
    (C.R.lie p).Weight u w (fun i => B.thetaMat τ (φ i)) := by
  obtain ⟨_,r,_⟩ := (B.rail_at ht).exists
  have hr := r.theta_weight p (fun i => (φ i).map Complex.re)
    (fun i γ => (Complex.abs_re_le_norm _).trans (h i γ)) u
  have hi := r.theta_weight p (fun i => (φ i).map Complex.im)
    (fun i γ => (Complex.abs_im_le_norm _).trans (h i γ)) u
  rw [funext (fun i => B.theta_split ht (φ i))]
  exact hr.add (hi.mult ((B.fit_thetaMat p _ ht).tame u))

lemma cheap_twist (ht : Small τ) (n : I → ℕ) :
    (C.R.lie p).Cheap n (fun _ => B.twistHue τ) :=
  ((B.fit_thetaMat p _ ht).tame _).cheap n (.refl _)

abbrev AQGood {a b : Log.Shape} (m : I → Matrix a b C.R.AQ) :=
  C.R.W.plotAQ.Good (.basic (fun _ => 0)) (m := fun _ => a) (n := fun _ => b) m

lemma lift_good (ht : Small τ) {z : I → Qbar}
    (hz : Common.BoundedArray.IsBounded z) :
    AQGood (C := C) (fun i => (B.formal (Formal.lift (z i)) τ).matrix) := by
  simp_rw [B.formal_lift ht]
  exact (B.toSpec.shows_lifted (fun _ : I => B.x) ht hz).good

lemma scalarLaws (ht : Small τ) : (B.path V p τ).ScalarLaws where
  cut_eq := by rw [path_arith,B.formal_one ht]; rfl
  support z := B.formal_over z ht
  theta_eval z := congrArg Proj.Hom.matrix (B.theta_eval z τ)
  theta_commute φ z := congrArg Proj.Hom.matrix (B.theta_formal φ z τ).symm
  lift_clear _ h := C.R.lie_clearAQ p (B.lift_good ht h)
  lift_tame _ h := ((C.R.lie_goodAQ_iff p).mp (B.lift_good ht h)).1.2.2
  theta_tame φ c h := (B.theta_weight p ht φ (w := fun _ => c)
    (fun i γ => (h i γ).trans (by linarith [Real.add_one_le_exp c])) 0).tame (.const ..)

variable {F : Finset (Place ℚ)} {a : Type} [Fintype a]

lemma Wax.mask_tone (w : Wax F a) (tag : w.s.tag ≠ B.rule.marker.tag) (U z) :
    Commute (w.mask B U) (B.tone z) := by
  refine Subtype.ext ?_
  change Commute (w.raw B U) (B.tune z)
  rw [tune]
  split
  · exact .zero_right _
  · exact B.rule.commute_dial _ _ _ _
      (fun b => C.R.mask_commute_proj B.axis w.s w.fit w.adm.valid U (u := B.rule.ori b) tag)
      (fun b => C.R.mask_commute_repl B.axis w.s w.fit w.adm.valid U (u := B.rule.ori b) tag)

lemma mask_arith (ht : Small τ) (w : Wax F a) (tag : w.s.tag ≠ B.rule.marker.tag) (U z) :
    Commute (B.bandMat ht (w.mask B U)) ((B.act τ).arith z) := by
  induction z using Formal.induction with
  | add _ _ h k => rw [map_add]; exact h.add_right k
  | smul _ _ h => rw [map_smul]; exact h.smul_right _
  | mul _ _ h k => rw [map_mul]; exact h.mul_right k
  | lift z =>
    rw [act_arith,B.formal_lift ht]
    exact ((w.mask_tone B tag U (Scale.num z)).map (B.bandMat ht)).smul_right (Scale.factor z : ℚ)⁻¹

lemma maskGood (ht : Small τ)
    {A : I → Type} [∀ i, Fintype (A i)] (w : ∀ i, Wax F (A i)) (U : ∀ i, Set (A i)) :
    AQGood (C := C) (fun i => B.bandMat ht ((w i).mask B (U i))) :=
  (B.toSpec.shows_act (fun _ : I => B.x) ht
    (C.R.tidy_mask (fun _ => B.axis) (fun i => (w i).s) (fun i => (w i).fit)
      (fun i => (w i).adm) (.const ..) U)
    (toll_pin F)
    (fun i => (w i).admits B _)).good

lemma band_one (ht : Small τ) : B.bandMat ht 1 = (B.path V p τ).cut :=
  congrArg Proj.Hom.matrix (B.act_one ht)

/-- Fix clearing and thickness once and for all. -/
structure Rig (V : Primary) (p : Nat.Primes) (τ : ℕ) where
  small : Small τ
  d : ℕ
  pos : 0 < d
  mask {F : Finset (Place ℚ)} {a : Type} [Fintype a] (w : Wax F a)
      (tag : w.s.tag ≠ B.rule.marker.tag) (U) :
    (B.path V p τ).GoodMask d (B.bandMat small (w.mask B U))

lemma rig (ht : Small τ) : Nonempty (B.Rig V p τ) := by
  obtain ⟨d,pd,h⟩ := B.gate_denominator p 1 ht
  refine ⟨ht,d,pd,fun {F} {a} _ w tag U => ?_⟩
  have f := ((w.steady B U).1)
  refine ⟨B.act_over ht f, ?_, ?_, ?_, B.mask_arith ht w tag U,
    fun φ => congrArg Proj.Hom.matrix (B.theta_act ht φ f)⟩
  · exact h F (w.mask B U) (by rw [one_smul]; exact w.admits B U)
  · rw [← B.band_one V p ht]
    exact (map_mul (B.bandMat ht) 1 _).symm.trans (congrArg _ (one_mul _))
  · rw [← B.band_one V p ht]
    exact (map_mul (B.bandMat ht) _ 1).symm.trans (congrArg _ (mul_one _))

open PathBand

structure Trip (B : Bead C) (V : Primary) (n : ℕ) (F : Finset (Place ℚ)) where
  v : Voyage V.obj.ι n
  fee : v.B.fee ≤ gate F


variable {B V p} {n : ℕ}

namespace Trip
variable (s : B.Trip V n F)

def play : B.WickPlay F s.v.B where
  pl := ⟨B.rule.marker.tag + 1⟩
  pay := s.fee

abbrev dyad := s.play.pair
abbrev aBox := s.play.a
abbrev b := s.play.b
abbrev c := s.play.c

def motion (σ i j) := s.v.term (s.dyad σ) i j

lemma admits (σ i j) : (s.motion σ i j).val.Admits ((3:ℕ) • gate F) := by
  rw [show (3:ℕ) = 2+1 from rfl,succ_nsmul,two_smul]
  exact (((s.aBox σ).admits B {i.val}).mul (s.b.admits B {j})).mul
    (s.c.admits B {k | s.v.B.select k = σ})

lemma sum_motion : ∑ σ, ∑ i, ∑ j, s.motion σ i j = 1 := by
  apply (show Function.Injective B.steadyRing.subtype from Subtype.val_injective)
  simp only [map_sum,map_one]
  exact s.play.pl.sum_a_b_c

end Trip

namespace Rig
variable (r : B.Rig V p τ)

/-- Arithmetic table. -/
@[instance_reducible] def table {t j : Log.Shape} (b : Bin B.steadyRing j)
    (tag : j → Sect t) (lam : j → V.obj.ι → ℤ)
    (u : j → Sect (V.obj.ι → ℤ)) : (B.path V p τ).Table t :=
  ⟨j,fun i => B.bandMat r.small (b.at' i),tag,lam,u⟩

@[instance_reducible] def chunk (s : B.Trip V n F) (σ : Bool) : (B.path V p τ).Chunk where
  patch := (s.v.c σ).tag
  a := r.table (s.dyad σ).eligible (fun i => (s.v.c σ).tagA i.val)
    (s.v.lamA σ) (s.v.trim σ).uA
  b := r.table (s.dyad σ).b (s.v.c σ).tagB (s.v.lamB σ) (s.v.trim σ).uB
  c := B.bandMat r.small (s.dyad σ).c

lemma term (s : B.Trip V n F) (σ i j) :
    (r.chunk s σ).term i j = B.bandMat r.small (s.motion σ i j) := by
  rw [Trip.motion,Voyage.term,map_mul,map_mul]; rfl

lemma sum_term (s : B.Trip V n F) :
    ∑ σ, ∑ i, ∑ j, (r.chunk s σ).term i j = (B.path V p τ).cut := by
  refine Eq.trans ?_ ((congrArg (B.bandMat r.small) s.sum_motion).trans
    (B.band_one V p r.small))
  simp only [r.term, map_sum]
  rfl

abbrev part {j : Type} (c : ℂ → ℝ) (φ : j → Sect ℂ) :=
  fun i => (φ i).map c

lemma table_hue (u : B.Rail τ) {t j : Log.Shape} (b : Bin B.steadyRing j)
    (tag : j → Sect t) (lam x φ) :
    (r.table b tag lam x).real φ =
      b.hue (u.spine p) (part Complex.re φ) + b.hue (u.spine p) (part Complex.im φ) * B.twistHue τ := by
  rw [b.hue_eq (u.spine p), b.hue_eq (u.spine p), Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have comm : Commute (B.twistHue τ) (rm (B.enact (b.at' i).val τ)) :=
    congrArg Proj.Hom.matrix (B.theta_act r.small _ (b.at' i).property.1).symm
  change B.thetaMat τ (φ i) * rm (B.enact (b.at' i).val τ) = _
  rw [B.theta_split r.small, add_mul, mul_assoc, comm.eq, ← mul_assoc]
  rfl

lemma table_one (u : B.Rail τ) {t j : Log.Shape} (b : Bin B.steadyRing j)
    (tag : j → Sect t) (lam x) :
    (r.table b tag lam x).real 1 = b.hue (u.spine p) 1 := by
  have e₁ : part Complex.re (j := j) 1 = 1 := by ext; rfl
  have e₂ : part Complex.im (j := j) 1 = 0 := by ext; rfl
  rw [r.table_hue u,e₁,e₂,map_zero,zero_mul,add_zero]

-- shrink field arguments syntax
variable {n : I → ℕ} {rules : LabelRules V.obj.ι}

lemma on_table (u : B.Rail τ) {t j : I → Log.Shape}
    {b : ∀ i, Bin B.steadyRing (j i)}
    (hb : (u.spine p).Cool 1 (fun i => (b i).dye (u.spine p)))
    {a : Sigma (fun i => (j i).carrier) → Type} [∀ i, Fintype (a i)]
    (w : ∀ i, Wax F (a i)) (hw : ∀ i, (w i).s.tag ≠ B.rule.marker.tag)
    (U : ∀ i, Set (a i))
    (m : ∀ i k, (b i).at' k = (w ⟨i,k⟩).mask B (U ⟨i,k⟩))
    (size : ∀ i, (Fintype.card (j i) : ℝ) ≤ Real.exp ((n i : ℝ)^3))
    (tag : ∀ i, j i → Sect (t i)) {lam : ∀ i, j i → V.obj.ι → ℤ}
    {x : ∀ i, j i → Sect (V.obj.ι → ℤ)}
    (hn : ∀ i, Grown p (n i))
    (bd : ∀ i k γ l, |(x i k γ l : ℝ)| ≤ stencil (n i)) :
    OnTable r.d n (fun i => r.table (b i) (tag i) (lam i) (x i)) := by
  have g : AQGood (C := C) (fun z : Σ i, (j i).carrier =>
      B.bandMat r.small ((b z.1).at' z.2)) := by
    simp_rw [m]
    exact B.maskGood r.small w U
  refine ⟨fun i => ⟨fun k => ?_,fun k l => ?_⟩,hn,bd,?_, C.R.lie_clearAQ p g,
    ((C.R.lie_goodAQ_iff p).mp g).1.2.2, fun φ hφ => ?_⟩
  · change (B.path V p τ).GoodMask r.d (B.bandMat _ _)
    rw [m]
    exact r.mask _ (hw _) _
  · change B.bandMat _ _ * B.bandMat _ _ = _
    rw [← map_mul,(b i).mul,apply_ite (B.bandMat r.small),map_zero]
    rfl
  · refine (((Bound.Poly.refl _).pow 3).exp).of_le' fun i => ?_
    rw [abs_of_nonneg (by positivity)]
    exact size i
  · simp_rw [r.table_hue u]
    exact (hb.cheap_hue (fun i j γ => (Complex.abs_re_le_norm _).trans (hφ i j γ))).add
      ((hb.cheap_hue (fun i j γ => (Complex.abs_im_le_norm _).trans (hφ i j γ))).mul
        (B.cheap_twist p r.small n))

lemma on_chunk (u : B.Rail τ) {k : ℕ} {x : V.obj.ι → ℤ}
    (s : ∀ i, B.Trip V (n i) F)
    (g : ∀ i, (s i).v.Good rules p x k F)
    (sub : ∀ m γ x y x' y', rules.translate m γ x x' → rules.translate m γ y y' →
      rules.translate m γ (x-y) (x'-y'))
    (hn : ∀ i, Grown p (n i)) (σ) :
    OnChunk rules x r.d k n (fun i => r.chunk (s i) σ) := by
  have h := u.chill p (fun i => (s i).play) (fun i => (s i).v.c σ)
  have cg := B.maskGood r.small (fun i => (s i).c)
    (fun i => {k | (s i).v.B.select k = σ})
  refine ⟨?_,?_,fun i => (g i).left σ, fun i => (g i).right σ,
    fun i => (g i).coarse σ,?_,
    ?_, fun i => r.mask (s i).c (Nat.succ_ne_self _) _, C.R.lie_clearAQ p cg,
    ((C.R.lie_goodAQ_iff p).mp cg).1.2.2⟩
  · exact r.on_table u h.eligible
      (fun z => (s z.1).aBox σ) (fun _ => Nat.succ_ne_self _) (fun z => {z.2.val})
      (fun _ _ => rfl) (fun i => (g i).sizeA σ) _ hn
      (fun i => (g i).boundA σ)
  · exact r.on_table u h.b
      (fun z => (s z.1).b) (fun _ => Nat.succ_ne_self _) (fun z => {z.2})
      (fun _ _ => rfl) (fun i => (g i).sizeB) _ hn
      (fun i => (g i).boundB σ)
  · intro i x y γ he
    change rules.translate _ _ _ (((s i).v.trim σ).u x y γ)
    rw [(s i).v.trim_same x y γ he]
    exact sub _ γ _ _ _ _ ((g i).translateB σ y γ) ((g i).translateA σ x γ)
  · intro φ f g hp hf hg
    have mono (c : ℂ → ℝ) (hc : ∀ z, |c z| ≤ ‖z‖) :=
      h.transfer (fun i => (φ i).map (fun x => c ∘ x))
        (fun i => part c (f i)) (fun i => part c (g i))
        (fun i γ j => (hc _).trans (hp i γ j))
        (fun i j γ => congrArg c (hf i j γ))
        (fun i j γ => congrArg c (hg i j γ))
    refine ((mono _ Complex.abs_re_le_norm).add
      ((mono _ Complex.abs_im_le_norm).mul_heavy (B.cheap_twist p r.small n).heavy)).eqn fun i => ?_
    unfold chunk
    dsimp only
    rw [r.table_one u,r.table_hue u,r.table_hue u,
      mul_add, ← mul_assoc, add_sub_add_comm, ← sub_mul]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Rig
