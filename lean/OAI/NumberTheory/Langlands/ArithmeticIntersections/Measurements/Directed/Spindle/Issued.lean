module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Price

/-! The curvature and rigidity claims in any cloud, from issuance. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle

open CategoryTheory.Langlands
open Curvature Pricing.Prism Spool
open scoped Ac

variable {I : Type} {c : Clock I} {D : Ac.{0}} [Tensor D] [Abel D] [Measured D]
  [LengthComplete D] [TensorMeasured D] {F : Frame c D} {h : F.Valid}

namespace Row

theorem on_spool (r : Row) (d : r.pos → Letter) (x : r.pos → Vapor h) :
    Spool F (copies c) (r.word d) (bus c r d) (paths c r d) (r.flag d x) := by
  induction r with
  | tip =>
    obtain ⟨v, hv⟩ := (x ()).gaussian
    refine .single _ (.of_forall fun i => ?_) hv
    change _ * (d ()).size = _
    let e : tip.word d ≃ (d ()).sym :=
      Equiv.piUnique (fun j : Unit => (d j).sym)
    rw [Nat.card_congr e, (d ()).size_eq]
  | ch s t ih ik =>
    let l := d ∘ Sum.inl
    let r := d ∘ Sum.inr
    let e : s.word l × t.word r ≃ (ch s t).word d :=
      (Equiv.sumPiEquivProdPi (fun j : s.pos ⊕ t.pos => (d j).sym)).symm
    have eqn : paths c (ch s t) d =
        code (zip (paths c s l) (paths c t r)) e := by
      funext i
      refine Equiv.ext fun z => funext fun j => funext fun k => ?_
      cases k <;> rfl
    rw [eqn]
    exact ((ih _ _).tensor (ik _ _)).recode e

open Filter

private theorem size (c : Clock I) (a : Letter) :
    WireSize c.timer (fun i => (battery c.timer a i).box) (spend c.timer a) := by
  exact panel_size (cell c a) (battery c.timer a) (.of_forall (total c a))

variable {C : Ac.{0}} [Tensor C] (k : Kit C)

private theorem valid (r : Row) (d : r.pos → Letter) (x : r.pos → Vapor h) :
    (shelf c.timer r.shape d x).Valid c.timer k := by
  induction r with
  | tip => exact Rack.valid_hor k (size c (d ())) (x ())
  | ch s t ih ik => exact (ih _ _).pair (ik _ _)

private abbrev Window (r : Row) (d : r.pos → Letter) (x : r.pos → Vapor h) :=
  Panel (node _ (valid k r d x)) (bus c r d)

private def screen (r : Row) :
    ∀ (d : r.pos → Letter) (x : r.pos → Vapor h), Window k r d x :=
  Row.rec (motive := fun r =>
      ∀ (d : r.pos → Letter) (x : r.pos → Vapor h), Window k r d x)
    (fun d _ => Panel.leaf k (cell c (d ())) (battery c.timer (d ())) (size c _))
    (fun _ _ l r d x =>
      (l (d ∘ Sum.inl) (x ∘ Sum.inl)).pair (r (d ∘ Sum.inr) (x ∘ Sum.inr))) r

variable (r : Row) (d : r.pos → Letter) (x : r.pos → Vapor h)

private theorem model_eq (i : I) :
    ((screen k r d x).model i).reindex (channel c r d i) = roll c.timer r.shape d i := by
  induction r with
  | tip => rfl
  | ch s t ih ik =>
    let e := (Equiv.sumPiEquivProdPi
      (fun j : s.pos ⊕ t.pos => full c.timer (d j) i)).symm
    exact congrArg₂ (fun a b => (Box.Model.prod a b).reindex e)
      (ih (d ∘ Sum.inl) (x ∘ Sum.inl)) (ik (d ∘ Sum.inr) (x ∘ Sum.inr))

private def Straight {X Y : C} (u : IsoA X Y) : Prop := ∃ e, u = IsoA.ofEq e

private theorem Straight.tensor {X Y X' Y' : C} {u : IsoA X Y} {v : IsoA X' Y'}
    (a : Straight u) (b : Straight v) : Straight (u.tensor v) := by
  obtain ⟨e, rfl⟩ := a
  obtain ⟨e', rfl⟩ := b
  subst Y Y'
  refine ⟨rfl, IsoA.ext ?_⟩
  change aid X ⊗ₐ aid X' = aid _
  simp

private theorem straight (i : I) : Straight ((screen k r d x).mount i) := by
  induction r with
  | tip => exact ⟨rfl, rfl⟩
  | ch s t ih ik =>
    exact (ih (d ∘ Sum.inl) (x ∘ Sum.inl)).tensor (ik (d ∘ Sum.inr) (x ∘ Sum.inr))

variable [QLinear C]

private theorem shifted {X : C} {α β : Type} (e : α ≃ β)
    {M : Box.Model α} {N : Box.Model β} (en : M.reindex e = N)
    {u : IsoA X (M.box.obj C)} (hu : Straight u) (v : N.box.obj C = X)
    {A : Matrix α α ℚ} {B : Matrix β β ℚ} (eqn : B.submatrix e e = A) :
    relocate C v (N.mat C N B) = u.hom ≫ₐ (M.mat C M A) ≫ₐ u.inv := by
  obtain ⟨_, rfl⟩ := hu
  subst N A X
  symm
  change aid _ ≫ₐ (M.mat C M (B.submatrix e e)) ≫ₐ aid _ = _
  simp only [Mor.seq_aid, Mor.aid_seq]
  rfl

variable (T : RatGate (fun j => (d j).sym))

private theorem show_eq :
    (fun i => showOn c.timer (s := r.shape) (.refl _) d x C i (powers T)) =
    (screen k r d x).gate (screen k r d x) (power (paths c r d) T) := by
  funext i
  refine shifted _ (model_eq k r d x i) (straight k r d x i)
    (roll_obj c.timer C _ _ _ _) ?_
  ext v w
  erw [Matrix.submatrix_apply, Matrix.submatrix_apply]
  unfold powers
  rw [Matrix.of_apply, finprod_eq_prod_of_fintype]
  rfl

variable {k} (cloud : Cloud k h) (l : cloud.Valid)

private theorem disp :
    cloud.ink.display h.toLaw l.engine _ _ (screen k r d x) = r.flag d x := by
  induction r with
  | tip =>
    refine Ink.display_leaf cloud.ink h.toLaw l.engine (X := cell c (d ()))
      (battery c.timer (d ())) (size c _) (x ()) ?_
    obtain ⟨_, hg⟩ := (x ()).gaussian
    exact hg.toCharge
  | ch s t ih ik =>
    exact (Ink.display_pair cloud.ink h.toLaw l.engine
      (screen k s (d ∘ Sum.inl) (x ∘ Sum.inl))
      (screen k t (d ∘ Sum.inr) (x ∘ Sum.inr))).trans
      (congrArg₂ (F.pack _ _) (ih _ _) (ik _ _))

include l in
theorem show_motion [SingAPI D] [Fintype (r.word d)] [DecidableEq (r.word d)]
    (u : T * T = 1) :
    cloud.deck.Motion c.timer (s := r.shape) (.refl _) d T x
      (r.excursion d x T u).toNNReal := by
  unfold Deck.Motion
  rw [show_eq k r d x T]
  exact Cloud.motion _ T u cloud l (screen k r d x) _ (disp _ _ _ _ l) (r.on_spool d x)

end Row

namespace Cloud

variable {C : Ac.{0}} [Tensor C] [QLinear C] {k : Kit C} (d : Cloud k h)
variable [PairAPI.{0}] [SingAPI D] {p : Price C (Vapor h)}

theorem starBound (l : d.Valid) (q : Quantitative c.timer (Vapor.gap h) d.deck p) :
    StarBound h := by
  intro x y hx hy a
  have hu : ‖a.u‖ = 1 := by nlinarith [a.norm_u h hx, norm_nonneg a.u]
  have hv : ‖a.v‖ = 1 := by nlinarith [a.norm_v h hy, norm_nonneg a.v]
  have ab := abs_real_inner_le_norm a.u a.v
  rw [hu, hv, mul_one, abs_le] at ab
  refine Real.le_coe_toNNReal _ |>.trans ?_
  refine q.rigidity (haze_cone h a) a.u_mem a.v_mem hu hv
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ (Real.cos_arccos ab.1 ab.2).symm ?_
  simp only [Function.comp_apply, a.put_u, a.put_v]
  exact d.star l hx hy

open Pricing

theorem arcPrice (l : d.Valid) {R}
    (is : Issued R c.timer (Vapor.gap h) k d.deck p)
    (q : Quantitative c.timer (Vapor.gap h) d.deck p) :
    ArcPrice h p.score.ordinary := by
  have ps : p.score.Law k.good := is.scoreLaw.law
  refine ⟨ps.ordinary_law is.cheap, ?_, ?_⟩
  · intro x y s t
    obtain ⟨_, hx⟩ := x.gaussian
    obtain ⟨_, hy⟩ := y.gaussian
    obtain ⟨a⟩ := (PairAPI.pair h hx hy).wedge
    have dxy := a.d_put a.u_mem a.v_mem
    rw [a.put_u, a.put_v] at dxy
    unfold Tensor.Price.gap
    rw [ps.ordinary_width, dxy]
    have e := is.cone_width (haze_cone h a) a.u_mem a.v_mem s t
    simp only [Function.comp_apply, a.put_u, a.put_v, Vapor.encode_read] at e
    rw [← e]
    congr
    exact Subsingleton.elim _ _
  · intro r b _ _ x T u
    have hf : involution (d := fun j => (b j).sym) T := by
      intro v w
      have e := Matrix.ext_iff.mpr u v w
      rw [Matrix.mul_apply, Matrix.one_apply] at e
      rw [finsum_eq_sum_of_fintype, e]
      split <;> simp_all only [↓reduceIte]
    rw [← Real.coe_toNNReal _ (show 0 ≤ r.excursion b x T u from sq_nonneg _)]
    exact q.curve (.refl _) b hf (r.show_motion b x T d l u)

theorem arc [KernelPlusAPI] (l : d.Valid) (duels : HasDuels c.timer k d.obs) : Arc h := by
  obtain ⟨_, _, issue⟩ := KernelPlusAPI.issue c.timer (Vapor.gap h)
  obtain ⟨_, is, q⟩ := issue (d.law l) (d.wire l) duels
  have st : StarBound h := d.starBound l q
  exact {
    price := ⟨_, d.arcPrice l is q⟩
    star := st
    pair := PairAPI.pair h
    rays hx hy a := ⟨a.norm_u h hx, a.norm_v h hy⟩
    read := Vapor.read_encode h
    recovered hx := ⟨fun _ _ => st.recovered hx, st.cost hx⟩ }

end Cloud

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
