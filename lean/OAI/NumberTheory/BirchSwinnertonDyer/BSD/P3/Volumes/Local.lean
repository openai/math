module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.LCDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lattice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Volumes.Haar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Volumes.Forms
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.QAdm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ChartGauge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ScalarMatrix
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.VolScalar
import OAI.NumberTheory.BirchSwinnertonDyer.Compact

/-!
# Local targets and forms in the standalone specification
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Volumes

open _root_.CategoryTheory CategoryTheory Limits SharedCat BSDSpec.Volumes

variable {P : Probe.{0}} [P.Saturated] {S : P.Stone}
variable {U X Y Z : (display S).Δ} {p : Nat.Primes}

attribute [local irreducible] SharedCat.Adic.Hat Frac.functor

lemma disc : Disc (haar S) X ↔ Vol.LCDiscrete X := by
  rw [Disc, lc, point_eq, haar_vol]
  exact ⟨fun ⟨h, k⟩ => h.discrete_iff.mpr k, fun h => ⟨h.lc, h.lc.discrete_iff.mp h⟩⟩

lemma compact : Compact (haar S) X ↔ Vol.LCCompact X := by
  rw [Compact, lc, whole_eq, haar_vol]
  exact ⟨fun ⟨h, k⟩ => h.compact_iff.mpr k, fun h => ⟨h.lc, h.lc.compact_iff.mp h⟩⟩

lemma ses_iff {C : Type*} [Category* C] [Abelian C]
    {X₁ X₂ X₃ : C} {f : X₁ ⟶ X₂} {g : X₂ ⟶ X₃} :
    SES f g ↔ IsSES f g := by
  exact ⟨fun ⟨h, s⟩ => ⟨⟨h, s.exact⟩, s.mono_f, s.epi_g⟩,
    fun s => ⟨s.zero, { exact := s.exact, mono_f := s.mono, epi_g := s.epi }⟩⟩

private lemma hull (q : Option ℕ) (i : X ⟶ Y) :
    Hull (Frac.IsLocal q) i ↔ Frac.Hull q i := by
  refine ⟨?_, fun h => ⟨h.loc, fun _ k => ⟨fun _ _ => h.ext k,
    fun _ => ⟨_, h.comp_desc k _⟩⟩⟩⟩
  rintro ⟨a, b⟩
  have h := Frac.hull_ι q X
  obtain ⟨g, hg⟩ := (b _ h.loc).2 (Frac.ι q X)
  change i ≫ g = _ at hg
  let e : Frac.obj q X ≅ Y := {
    hom := h.desc a i
    inv := g
    hom_inv_id := h.ext h.loc (by rw [h.comp_desc_assoc, hg, Category.comp_id])
    inv_hom_id := (b _ a).1 (by
      dsimp only
      rw [← Category.assoc, hg, h.comp_desc, Category.comp_id])
  }
  have hh : Frac.ι q X ≫ e.hom = i := h.comp_desc a i
  exact hh ▸ h.post e

lemma ud : UD X ↔ Frac.IsLocal none X := (Frac.isLocal_none_iff _).symm

lemma hull_ud (i : X ⟶ Y) : Hull UD i ↔ Frac.Hull none i := by
  rw [show (UD : (display S).Δ → Prop) = _ from funext fun _ => propext ud]
  exact hull _ i

lemma inverts : Inverts p X ↔ Frac.IsLocal (some p.val) X := (Frac.isLocal_some_iff ..).symm

lemma hull_p (p : Nat.Primes) (i : X ⟶ Y) :
    Hull (Inverts p) i ↔ Frac.Hull (some p.val) i := by
  rw [show (Inverts p : (display S).Δ → Prop) = _ from funext fun _ => propext inverts]
  exact hull _ i

open Adic in
lemma complete : BSDSpec.Volumes.Complete p X ↔ Adic.Complete p.val X := by
  constructor
  · intro h
    have z : Separated p X := separated_of_hom_ext (by
      intro W f g e
      have k := h W (fun n => g ≫ modπ _ _) (fun _ _ _ _ e => by rw [Category.assoc, e])
      exact k.unique e (fun _ => rfl))
    obtain ⟨r, hr⟩ := (h _ (Hat.π p X) (by
      intro m n hmn r e
      have e' : r = Red.restrict (pow_dvd_pow _ hmn) X :=
        (cancel_epi (Adic.mk ..)).1 (e.trans (Red.mk_restrict ..).symm)
      rw [e']; exact Hat.π_restrict _ _ hmn)).exists
    exact z.complete r hr
  · intro h W g e
    refine ⟨_, h.lift_mk g (fun le => e _ _ le _ (Red.mk_restrict (pow_dvd_pow _ le) _)), ?_⟩
    intro y hy; exact h.hom_ext fun n => (hy n).trans (h.lift_mk ..).symm

lemma pcompact : PCompact p X ↔ Vol.PCompact p X := by
  unfold PCompact
  rw [complete]
  simp_rw [entropy_eq]
  exact ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

lemma chart : ∀ {i : U ⟶ X}, Chart p i ↔ Vol.PChart p i := by
  intro i
  rw [Chart, pcompact, hull_p]
  constructor
  · rintro ⟨pc, t, h⟩
    have := (pc.chart (t p p.prop.pos)).mono
    exact ⟨pc, h, by rw [← h.ι_iso]; infer_instance⟩
  · intro hi
    refine ⟨hi.pc, fun n hn => ?_, hi.hull⟩
    have := hi.mono
    have : IsIso (n • 𝟙 X) := by
      rw [← hi.scalars.natCast]
      exact hi.scalars.isIso (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn.ne'))
    have e : (n • 𝟙 U) ≫ i = i ≫ (n • 𝟙 X) := by simp
    exact mono_of_mono_fac e

lemma pban : PBan p X ↔ Vol.PBan p X := by
  unfold PBan; simp_rw [chart]; rfl

attribute [local instance] Abelian.hasFiniteBiproducts

private lemma matrix {K : Type} [NontriviallyNormedField K] (x : Vol.LC X)
    (σ : Vol.Scalars K X) {d : ℝ}
    (h : ∀ a : K, a ≠ 0 → Vol.logDet (σ a) = d * Real.log ‖a‖)
    {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (hM : M.det ≠ 0) :
    let F := fun _ : Fin n => X
    LC (⨁ F) ∧ ∃ f : ⨁ F ⟶ ⨁ F,
      (∀ i j, biproduct.ι F j ≫ f ≫ biproduct.π F i = σ (M i j)) ∧
      IsIso f ∧ (haar S).logDet f = d * Real.log ‖M.det‖ := by
  intro F
  have z : Vol.LC (⨁ F) := Vol.LC.iso (Vol.LC.prop_product (fun _ => x))
    (biproduct.isoProduct F).symm
  let b : Parts F (⨁ F) := {
    ι := biproduct.ι F
    π := biproduct.π F
    ι_π := by simp
    ι_π_ne := by intros; rw [biproduct.ι_π, _root_.dite_eq_right (by assumption)]
    sum_id := ⟨_, biproduct.total⟩
  }
  refine ⟨lc.mpr z, b.scalarMatrix σ M, fun i j => b.ι_scalarMatrix_π σ M j i,
    b.isIso_scalarMatrix σ hM, ?_⟩
  rw [haar_logDet, ← h _ hM]
  exact (Vol.haarDet P).iso_scalarMatrix b σ x z M hM

-- iso proof as in Vol.Impl.ExactRank.finite_iso (module reference);
-- biprod and cut adapted from Vol.Impl.FormAbelian.

private lemma fb_iso (x : Vol.FiniteBan X) (e : X ≅ Y) : Vol.FiniteBan Y :=
  ⟨x.lc.iso e, ⟨x.banach.induced (inv e.hom) (x.banach.isClosed_iso _)
    _ (x.banach.scalar.inter_transport e).inv⟩⟩

open Probe.RAb in
private lemma fb_sum (x : Vol.FiniteBan X) (y : Vol.FiniteBan Y) :
    Vol.FiniteBan (X ⊞ Y) :=
  fb_iso (S := S) ⟨x.lc.prod y.lc, ⟨x.banach.prod y.banach⟩⟩
    ((prodIsLimit X Y).conePointUniqueUpToIso (BinaryBiproduct.isLimit X Y))

private lemma cut (y : Vol.FiniteBan Y) {f : X ⟶ Y} {g : Y ⟶ Z}
    (s : IsSES f g) (z : Vol.LC Z)
    (w : ∀ c, f ≫ y.banach.scalar c ≫ g = 0) :
    FiniteBan X ∧ FiniteBan Z := by
  have := s.mono
  have := s.epi
  have l := y.banach.isLC y.lc
  constructor
  · have t := fun c => s.lift_f (f ≫ y.banach.scalar c) (by rw [Category.assoc, w])
    let σ := y.banach.scalar.ofMono f _ t
    have hc := (l.isClosed_iff _).mpr (y.lc.closed_mk_of_exact z s.toExactPair)
    exact finiteBan.mpr ⟨y.lc.of_exact z s.toExactPair, ⟨y.banach.induced f hc σ t⟩⟩
  · have t := fun c => (s.g_desc _ (w c)).symm
    exact finiteBan.mpr ⟨z, ⟨y.banach.quotient g (l.isClosed_kernel z g)
      (y.banach.scalar.ofEpi g _ t) t⟩⟩

def arch (S : P.Stone) : Arch (haar S) where
  dim := Vol.dim
  scalar h := (finiteBan.mp h).banach.scalar.ringHom
  lc h := lc.mpr (finiteBan.mp h).lc
  nonnegative _ := Vol.dim_nonneg _
  zero h := (finiteBan.mp h).dim_eq_zero_iff
  iso e h := by
    have y := fb_iso (finiteBan.mp h) e
    exact ⟨finiteBan.mpr y, (finiteBan.mp h).dim_iso y e⟩
  sum h k := finiteBan.mpr (fb_sum (finiteBan.mp h) (finiteBan.mp k))
  additive _ _ s x y z :=
    (finiteBan.mp x).dim_ses_finite (finiteBan.mp y) (finiteBan.mp z) (ses_iff.mp s)
  linear h k f :=
    Vol.Ban.linear (X := (finiteBan.mp h).ban) (Y := (finiteBan.mp k).ban) f
  matrix h _ M := by
    have b := finiteBan.mp h
    exact matrix b.lc b.banach.scalar (fun _ h => b.finite_ban.logDet_scalar h) M
  cut h _ _ s z := cut (finiteBan.mp h) (ses_iff.mp s) (lc.mp z)
  pin {X} h _ _ g := by
    obtain ⟨H, rfl, rfl⟩ := of_ban g
    have b := finiteBan.mp h
    refine ⟨congrArg Vol.Scalars.ringHom (Vol.Scalars.ext fun c => ?_),
      (dimension_eq H).trans (H.rank_eq b)⟩
    simpa only [Category.comp_id, Category.id_comp] using!
      Vol.Ban.linear (X := ⟨X,H⟩) (Y := b.ban) (𝟙 X) c

lemma arch_dim : (arch S).dim X = Vol.dim X := by rfl

def adic (S : P.Stone) (p : Nat.Primes) : Adic (haar S) p where
  dim := Vol.pdim p
  scalar h := (pban.mp h).scalars.ringHom
  lc h := lc.mpr (pban.mp h).lc
  nonnegative h := Vol.PBan.nonneg (pban.mp h)
  zero h := Vol.PBan.pdim_eq_zero (pban.mp h)
  iso e h := ⟨pban.mpr ((pban.mp h).iso e), Vol.PBan.pdim_iso (pban.mp h) e⟩
  sum h k := by
    obtain ⟨_, _, x⟩ := pban.mp h
    obtain ⟨_, _, y⟩ := pban.mp k
    exact pban.mpr (x.biprod y).pban
  additive _ _ s x y z :=
    Vol.PBan.pdim_ses (pban.mp x) (pban.mp y) (pban.mp z) (ses_iff.mp s)
  linear h k f := (pban.mp h).inter (pban.mp k) f
  matrix h _ M := matrix (pban.mp h).lc _ (Vol.PBan.logDet_scalar (pban.mp h)) M
  compact h := compact.mpr (pcompact.mp h).compact
  embeds _ h := ⟨(chart.mp h).mono, disc.mpr (chart.mp h).discrete⟩
  cut _ _ _ h s z k := by
    obtain ⟨_, _, _, _, _, _, t, e, d, a, c⟩ :=
      Vol.PChart.cut (ses_iff.mp s) (chart.mp h) (lc.mp z) (inverts.mp k)
    exact ⟨_, _, _, _, _, _, ses_iff.mpr t, e, d, chart.mpr a, chart.mpr c⟩
  dimension _ h := by rw [entropy_eq]; exact Vol.PChart.pdim_eq (chart.mp h)
  pin h _ _ a k := by
    refine ⟨_, ((pban.mp h).act (chart.mp k) a).symm, fun n => ?_⟩
    have e : (PadicInt.toZModPow n a).val = a.appr n := by
      change (a.appr n : ZMod (p.val ^ n)).val = _
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (a.appr_lt n)]
    rw [← e]
    exact Adic.act_mk ..
  ball h _ _ k := by
    obtain ⟨B, g, e⟩ := (chart.mp k).exists_gauge (pban.mp h).scalars p.prop.one_lt
    refine ⟨_, good g, fun t ht => ?_⟩
    rw [readGauge, e t ht, whole_eq, push_eq]
    rfl

lemma adic_dim : (adic S p).dim X = Vol.pdim p X := by rfl

lemma isForm (f : X ⟶ Y) : IsForm (haar S) f ↔ Vol.IsForm f := by
  simp only [IsForm, disc, compact, finiteBan, entropy_eq]
  exact ⟨fun ⟨x, y, k, d, c⟩ => .of_lattice x y k ⟨y.lc, d, c⟩,
    fun h => ⟨h.src, h.tgt, h.ker, h.lattice.discrete, h.lattice.compact⟩⟩

open Probe.RAb in
lemma translate_eq (A : Part X) (a : ℝ) :
    translate (haar S).vol a (readPart A) = Vol.volAt a A := by
  rw [translate, haar_vol]; rfl

lemma real_origin {f : X ⟶ Y} (h : Vol.IsForm f) :
    RealOrigin (haar S) f (Vol.integralOrigin f) := by
  unfold RealOrigin
  intro Λ
  refine ⟨Vol.counting (Λ : P.RAb), Vol.probability (cokernel Λ.arrow), ?_, ?_, ?_⟩
  · rw [point_eq, translate_eq]; exact h.lattice.discrete.counting_norm
  · rw [whole_eq, translate_eq]; exact h.lattice.compact.probability_norm
  · rw [haar_defect, entropy_eq]
    rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Volumes
