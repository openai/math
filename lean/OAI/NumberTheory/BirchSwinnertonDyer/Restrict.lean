module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SensorAtlas.Move
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Doubling.Doubling
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Specialize
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Up.UpSat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Towers
import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.RoofEquiv
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FinMetric


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
open scoped ENNReal

open BSD

/-! ### Auxiliary saturation

For finite coefficients we have the star operation on subgroups.
We'll freely go up to a saturation to reason with specialized score
expressions under their roofs there. This allows working with groups
at either site uniformly; all relevant sections and lattice calculations
transfer exactly.
-/

namespace BSDSpec.Skylark.Patterns.Model

open SharedCat Probe Stone

variable {S : Type} [SemilatticeInf S] {v : S → ℝ}
  {G : Type} [Group G] {A : Action v G} (N : Model A)
  {M : Type} [AddCommGroup M] [Finite M]

theorem plus (X Y : (N.q.W M).Part) :
    N.q.transfer (X + Y) = N.q.transfer X + N.q.transfer Y :=
  N.q.transfer_add (S := ⊤) (Set.finite_univ) (by simp) Y

theorem isGroup (X : Subobject (N.q.W M)) :
    (N.q.transfer X.part).IsGroup :=
  .of_eq (by rw [← plus,X.isGroup_part.add_self])
    (by rw [← Privacy.transfer_neg,X.isGroup_part.neg_eq])

def starSub (X : Subobject (N.q.W M)) : Subobject (N.up.q.W M) := (N.isGroup X).subobject

theorem star_part (X : Subobject (N.q.W M)) :
    (N.starSub X).part = N.q.transfer X.part :=
  RAb.Part.IsGroup.part_subobject _

theorem star_injective : Function.Injective (N.starSub (M := M)) :=
  fun _ _ e => Subobject.part_injective (N.q.transfer_injective
    (by rw [← star_part, ← star_part,e]))

theorem star_mono : Monotone (N.starSub (M := M)) := by
  intro X Y h
  rwa [← Subobject.part_le_iff,star_part,star_part,Privacy.transfer_le,
    Subobject.part_le_iff]

theorem star_inf (X Y : Subobject (N.q.W M)) :
    N.starSub (X ⊓ Y) = N.starSub X ⊓ N.starSub Y :=
  Subobject.part_injective (by simp only [Subobject.part_inf,star_part,Privacy.transfer_inf])

theorem star_sup (X Y : Subobject (N.q.W M)) :
    N.starSub (X ⊔ Y) = N.starSub X ⊔ N.starSub Y :=
  Subobject.part_injective (by simp only [Subobject.part_sup,star_part,plus])

theorem star_esize (X : Subobject (N.q.W M)) : esize (N.starSub X) = esize X := by
  rw [esize_eq,esize_eq,star_part,← RAb.Part.bot_eq_zero,← RAb.Part.bot_eq_zero,
    ← Privacy.h_transfer N.q, Privacy.transfer_bot]

theorem sub_star (g : G) (X : Subobject (N.q.W M)) :
    N.up.sub M g (N.starSub X) = N.starSub (N.sub M g X) :=
  Subobject.part_injective (by
    rw [sub,sub, Relabel.Iso.sub_part,star_part,star_part,Relabel.Iso.sub_part]
    exact (N.maps_q g).part_transfer X.part)

theorem star_W (s) :
    N.starSub (N.W M s) = N.up.W M s :=
  Subobject.part_injective ((N.star_part _).trans (N.q.transfer_group (N.q_le s) M))

end BSDSpec.Skylark.Patterns.Model

open BSDSpec.Skylark.Patterns

namespace BSD.P2.SensorAtlas
open SharedCat Probe Stone Colors

variable {A : SensorAtlas} (F : A.Frame) (N : A.Model)
variable (M : Type) [AddCommGroup M] [Finite M]
variable {R : A.Reservation}

namespace Frame

@[expose] public section

theorem bounded (i) : (F.readings i).Bounded :=
  A.J.restricts.onRect_bounded _ i

def row (x : F.L) : Subobject (N.q.W M) :=
  N.W M (F.put x)

omit [Finite M] in
theorem row_mono : Monotone (F.row N M) :=
  (N.W_mono _).comp F.put_mono

omit [Finite M] in
theorem row_inf {x y} (hx : F.Sensor x) (hy : F.Sensor y) :
    F.row N M (x ⊓ y) = F.row N M x ⊓ F.row N M y := by
  rw [row,F.put_inf hx hy,N.W_inf]
  rfl

omit [Finite M] in
theorem row_bot : F.row N M ⊥ = ⊥ :=
  N.W_bot _ (by rw [F.put_bot]; exact A.v_bot)

variable {M N} (D : N.Seed M R.region)

def band (x : F.L) : Subobject (N.q.W M) :=
  D.fiber (F.put x)

theorem band_mono : Monotone (F.band D) :=
  D.mono.comp F.put_mono

theorem band_le (x) : F.band D x ≤ F.row N M x :=
  D.le_W _

end

open Doubling

abbrev roof := (F.calibrated N).up.roof M
abbrev lift := (F.calibrated N).up.specialize M

theorem cut_lift (x) : (F.lift N M x).cut = N.starSub (F.row N M x) :=
  (N.star_W _).symm

theorem lift_scale :
    SensorScale F.readings (F.lift N M) (Real.log (Nat.card M) * (A.mass F.X)⁻¹) :=
  (F.calibrated N).up.specialize_scale M

abbrev tests := Term (F.I × (Cell ⊕ JetIndex))

def readingsUp := (F.lift_scale N M).scores

theorem boundedUp (i) : (F.readingsUp N M i).Bounded :=
  (F.lift_scale N M).bounded_scores F.bounded i

def eval (e : F.tests) : Score (UnderRoof (F.roof N M)) :=
  e.eval (F.readingsUp N M)

theorem eval_l2 (e : F.tests) : (F.eval N M e).L2 :=
  (e.bounded_eval (F.boundedUp N M)).l2

theorem eval_level (e : F.tests) (t) :
    (F.eval N M e).level t = F.lift N M ((e.eval F.readings).level t) := by
  rw [eval,readingsUp,(F.lift_scale N M).eval_scores F.bounded,SensorScale.level_map]

variable {N M} (D : N.Seed M R.region)

def piece : UnderRoof (F.roof N M) :=
  ⟨N.starSub (F.band D ⊤), (N.star_mono (F.band_le D ⊤)).trans (N.star_W _).le⟩

theorem band_size {x} (hx : F.put x ∈ R.region.free) :
    rsize (N.starSub (F.band D x)) = D.fraction * size (F.lift N M x) := by
  have hn := mul_nonneg (N.vol_nonneg (F.put x))
    (Real.log_nonneg (Nat.one_le_cast.mpr (Nat.card_pos (α := M))))
  rw [UnderRoof.size_eq, cut_lift, row, band, rsize, rsize, N.star_esize, N.star_esize,
    D.fiber_frac hx, N.esize_W, ENNReal.toReal_ofReal (mul_nonneg D.frac_nn hn),
    ENNReal.toReal_ofReal hn]

theorem band_retained (x) :
    N.starSub (F.band D x) ≤ (F.lift N M x ⊓ F.piece D).cut := by
  rw [UnderRoof.cut_inf, cut_lift]
  exact le_inf (N.star_mono (F.band_le D _)) (N.star_mono (F.band_mono D le_top))

section Copy
variable (E : A.Frame) {g : A.C.G}

theorem copied_size {x : UnderRoof (F.roof N M)} {y : UnderRoof (E.roof N M)}
    (h : N.up.sub M g x.cut = y.cut) :
    size y = scale g * size x := by
  rw [UnderRoof.size_eq,UnderRoof.size_eq,← h,rsize,rsize,N.up.esize_sub,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (A.action.pos g).le]
  rfl

theorem copies (away : Away F.X R.T) (hg : g ∈ R.region.allowed)
    {e : F.tests} {e' : E.tests}
    (ht : act g (F.put ⊤) = E.put ⊤)
    (hl : ∀ t, act g (F.put ((e.eval F.readings).level t)) =
      E.put ((e'.eval E.readings).level t)) :
    Copies (F.eval N M e) (F.piece D) (E.eval N M e') (E.piece D) (scale g) := by
  have row {x y} (h : act g (F.put x) = E.put y) :
      N.up.sub M g (F.row N.up M x) = E.row N.up M y :=
    (N.up.sub_W ..).trans (congrArg (N.up.W M) h)
  have b : N.up.sub M g (F.piece D).cut = (E.piece D).cut :=
    (N.sub_star ..).trans <| congrArg _ <|
      (D.sub_fiber hg (free away (IsSensor.top _))).trans (congrArg D.fiber ht)
  have l t :
      N.up.sub M g ((F.eval N M e).level t).cut = ((E.eval N M e').level t).cut := by
    rw [eval_level, eval_level]
    exact row (hl t)
  refine ⟨scale_pos g, copied_size F E (row ht),
    copied_size F E b, fun t => copied_size F E (l t), fun t => copied_size F E ?_⟩
  rw [UnderRoof.cut_inf, UnderRoof.cut_inf, map_inf, l, b]

end Copy

variable {F} {E : A.Frame} (d : Disjoint F.X E.X)

section Pair

def testL (e : F.tests) : (F.pair E d).tests :=
  e.rename (Prod.map Sum.inl id)

def testR (e : E.tests) : (F.pair E d).tests :=
  e.rename (Prod.map Sum.inr id)

theorem testL_level (e : F.tests) (t) :
    ((testL d e).eval (F.pair E d).readings).level t =
      A.left F.pole E.pole ((e.eval F.readings).level t) :=
  (A.left_level ..).symm

theorem testR_level (e : E.tests) (t) :
    ((testR d e).eval (F.pair E d).readings).level t =
      A.right F.pole E.pole ((e.eval E.readings).level t) :=
  (A.right_level ..).symm

public theorem Rich.pair {T} (hf : F.Rich T) (he : E.Rich T) (d) :
    (F.pair E d).Rich T := by
  have eq := A.size_left F.pole E.pole ⊤
  rw [A.left_top] at eq
  exact ⟨hf.nonempty.map Sum.inl, hf.away.union he.away,
    eq.symm ▸ mul_pos hf.pos he.pos⟩

variable (N M)

theorem independent (pos : 0 < size (⊤ : E.L)) (e : F.tests) (e' : E.tests) :
    Independent ((F.pair E d).eval N M (testL d e))
      ((F.pair E d).eval N M (testR d e')) := by
  intro t
  rw [eval_level, testR_level]
  let y := (e'.eval E.readings).level t
  have hy := A.right_sensor F.pole E.pole (show E.Sensor y from IsSensor.level _ _ _)
  let r := size y / size (⊤ : E.L)
  have h₀ : r * size (⊤ : E.L) = size y := div_mul_cancel₀ _ pos.ne'
  let φ := (F.pair E d).lift N M
  have h := (F.pair E d).lift_scale N M
  have aux {x} (hx : F.Sensor x) :
      size (φ (A.left F.pole E.pole x) ⊓ φ (A.right F.pole E.pole y)) =
        r * size (φ (A.left F.pole E.pole x)) := by
    have hx' := A.left_sensor F.pole E.pole hx
    rw [← h.inf hx' hy, h.size_eq (hx'.inf hy), h.size_eq hx',
      A.size_pair, A.size_left, ← h₀]
    ring
  refine ⟨r, ?_, fun s => ?_⟩
  · have l := aux (IsSensor.top _)
    rwa [A.left_top,show φ ⊤ = ⊤ from h.top,top_inf_eq] at l
  · rw [eval_level,testL_level]
    exact aux (IsSensor.level _ _ _)

end Pair

/-- Clone this frame twice away from reserved blocks. -/
theorem clones (h : F.Rich R.T) :
    ∃ m n : A.Plan F.I,
      (F.atPlan m).Rich R.T ∧ (F.atPlan n).Rich R.T ∧
      Disjoint (F.atPlan m).X (F.atPlan n).X ∧
      (F.atPlan m).Rooted ⊤ ∧ (F.atPlan n).Rooted ⊤ := by
  have make {T} := fun ht : Room T =>
    fresh_plan h.nonempty F.pole (IsSensor.top _) h.pos ht
  obtain ⟨m, a, r⟩ := make R.room
  obtain ⟨n, b, s⟩ := make (R.room.union_countable m.X.countable_toSet)
  have c : Away n.X R.T := fun _ hx ht => b hx (Or.inl ht)
  have d : Disjoint m.X n.X :=
    Finset.disjoint_left.mpr (fun _ hx hy => b hy (Or.inr hx))
  exact ⟨m,n,⟨h.nonempty,a,h.pos⟩,⟨h.nonempty,c,h.pos⟩,d,r,s⟩

theorem clone_left (h : F.Rich R.T) (m : A.Plan F.I)
    (hm : (F.atPlan m).Rich R.T) (he : E.Rooted ⊤)
    (d : Disjoint (F.atPlan m).X E.X) (e : F.tests) :
    let K := (F.atPlan m).pair E d
    ∃ c, Copies (F.eval N M e) (F.piece D) (K.eval N M (testL d e)) (K.piece D) c := by
  intro K
  obtain ⟨g,hg,p⟩ := F.plan.can_send m R.room h.away hm.away
  have move {x} (hx : F.Sensor x) :
      act g (F.put x) = K.put (A.left (F.atPlan m).pole E.pole x) :=
    (F.act_put p hx).trans (put_left d hx he).symm
  refine ⟨_, F.copies D K h.away hg ?_ (fun t => ?_)⟩
  · simpa only [A.left_top] using move (IsSensor.top _)
  · rw [testL_level]
    exact move (IsSensor.level _ _ _)

theorem clone_right (h : F.Rich R.T) (n : A.Plan F.I)
    (hn : (F.atPlan n).Rich R.T) (he : E.Rooted ⊤)
    (d : Disjoint E.X (F.atPlan n).X) (e : F.tests) :
    let K := E.pair (F.atPlan n) d
    ∃ c, Copies (F.eval N M e) (F.piece D) (K.eval N M (testR d e)) (K.piece D) c := by
  intro K
  obtain ⟨g,hg,p⟩ := F.plan.can_send n R.room h.away hn.away
  have move {x} (hx : F.Sensor x) :
      act g (F.put x) = K.put (A.right E.pole (F.atPlan n).pole x) :=
    (F.act_put p hx).trans (put_right d he hx).symm
  refine ⟨_, F.copies D K h.away hg ?_ (fun t => ?_)⟩
  · simpa only [A.right_top] using move (IsSensor.top _)
  · rw [testR_level]
    exact move (IsSensor.level _ _ _)

theorem bound (n : ℕ) (h : F.Rich R.T) (e : F.tests) :
    Bound n (F.eval N M e) (F.piece D) := by
  induction n generalizing F with
  | zero => exact bound_zero (F.eval_l2 ..) _
  | succ k ih =>
    obtain ⟨m,n,hm,hn,d,r,s⟩ := clones h
    obtain ⟨_,p⟩ := clone_left D h m hm s d e
    obtain ⟨_,q⟩ := clone_right D h n hn r d e
    exact bound_succ (F.eval_l2 ..) (eval_l2 ..) (eval_l2 ..) p q
      (independent N M d hn.pos e e)
      (ih (hm.pair hn d) (.add (testL d e) (testR d e)))

theorem decouples (h : F.Rich R.T) :
    Decoupled (F.readingsUp N M) (F.piece D) D.fraction := by
  refine decoupled (F.boundedUp N M) ?_ ?_ (fun n => bound D n h)
  · exact F.band_size D (free h.away (IsSensor.top _))
  · rintro _ ⟨e,rfl⟩
    change _ * size ((F.eval N M e).level 0) ≤ size ((F.eval N M e).level 0 ⊓ F.piece D)
    rw [eval_level, ← F.band_size D (free h.away (IsSensor.level _ _ _))]
    exact rsize_mono (F.band_retained D _) (UnderRoof.finite _)

theorem restricts (h : F.Rich R.T) {x} (hx : F.Sensor x) :
    F.row N M x ⊓ F.band D ⊤ = F.band D x := by
  apply N.star_injective
  rw [N.star_inf, ← cut_lift]
  refine (eq_of_rsize (F.band_retained D x) (UnderRoof.finite _) ?_).symm
  rw [F.band_size D (free h.away hx)]
  exact ((decouples D h).exact_size ((F.lift_scale N M).isSensor F.bounded hx)).le

theorem projects_here (h : F.Rich R.T) {x y} (hx : F.Sensor x) (hy : F.Sensor y) :
    (F.row N M x ⊔ F.band D ⊤) ⊓ (F.row N M y ⊔ F.band D ⊤) =
      (F.row N M x ⊓ F.row N M y) ⊔ F.band D ⊤ := by
  apply N.star_injective
  simp only [N.star_inf,N.star_sup,← cut_lift]
  exact congrArg UnderRoof.cut
    ((decouples D h).project ((F.lift_scale N M).isSensor F.bounded hx)
      ((F.lift_scale N M).isSensor F.bounded hy))

end Frame

variable {N M} (D : N.Seed M R.region)

public theorem tight : D.Tight := by
  apply D.tight_of
  intro s hs t ht
  obtain ⟨F,h,⟨x,hx,rfl⟩,y,-,rfl⟩ := rich_common R.room hs ht
  rw [inf_comm]
  exact (inf_le_inf le_rfl (F.band_mono D le_top)).trans_eq
    (Frame.restricts D h hx)

/-- Passing from the local to global quotient. -/
theorem proj_of_local {L : Type*} [Lattice L] [IsModularLattice L]
    {x y h a b : L} (hx : x ≤ a) (hy : y ≤ a) (hb : h ⊓ a = b)
    (eq : (x ⊔ b) ⊓ (y ⊔ b) = x ⊓ y ⊔ b) :
    (h ⊔ x) ⊓ (h ⊔ y) = h ⊔ (x ⊓ y) := by
  refine le_antisymm ?_
    (le_inf (sup_le_sup le_rfl inf_le_left) (sup_le_sup le_rfl inf_le_right))
  rw [sup_inf_assoc_of_le _ le_sup_left]
  apply sup_le le_sup_left
  have hi : x ⊓ (h ⊔ y) ≤ y ⊔ b := by
    rw [← hb, ← sup_inf_assoc_of_le _ hy, sup_comm y h]
    exact le_inf inf_le_right (inf_le_left.trans hx)
  refine (le_inf (inf_le_left.trans le_sup_left) hi).trans (eq.le.trans ?_)
  exact sup_le le_sup_right (hb.ge.trans (inf_le_left.trans le_sup_left))

public theorem projects : D.Projects := by
  intro s t hs ht
  obtain ⟨F,h,⟨x,hx,rfl⟩,y,hy,rfl⟩ := rich_common R.room hs ht
  exact proj_of_local (F.row_mono N M le_top) (F.row_mono N M le_top)
    (tight D (Frame.free h.away (IsSensor.top _))) (Frame.projects_here D h hx hy)

end BSD.P2.SensorAtlas

end OAI.NumberTheory.BirchSwinnertonDyer
