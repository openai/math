module

public import OAI.NumberTheory.Langlands.EN.Scene
import OAI.NumberTheory.Langlands.EN.EmitterPull
import OAI.NumberTheory.Langlands.FlagTransfer
import OAI.NumberTheory.Langlands.ArrowSys.ArrowBasic

/-!
# Existence of the emitter arrow system

Arrows mean emission in reverse. Transport along label isomorphisms
is constructed by pullback with sufficiently low floor. Consequently
it is isometric and rank-preserving.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.EN

open ALab

namespace EmArrow

variable [EmErrorTheorem]
  {K : LabelKit} {G : Geo K} [Control G] [Split G]
  {P : Plan K} (hr : RatesOK G P.N) {X Y : P.rows}

def arr (x : Em G (P.label X)) (f : Mor X Y) (y : Em G (P.label Y)) : Prop :=
  Emit (P.label X) (P.repr f).toMap y.state x.state

include hr

theorem arr_dual' (f : Approx P.N (P.label X) (P.label Y))
    (x : Em G (P.label X)) (y : Em G (P.label Y)) :
    arr y (P.dual X Y f) x ↔ Emit _ f.toMap x.state y.state :=
  (EmErrorTheorem.errors hr).congr _ _ x.capped y.capped
    (P.dual_eq.mp (P.dual_repr _))

theorem arr_exact' (f : Hom (P.label X) (P.label Y))
    (x : Em G (P.label X)) (y : Em G (P.label Y)) :
    arr y (P.exact X Y f) x ↔ Emit _ f.toMap x.state y.state :=
  arr_dual' hr _ _ _

theorem candidate (e : IsoA X Y) (x : Em G (P.label X)) (a : ℝ) (h : Em.c G _ a ≤ x) :
    arr x e.hom (x.pull hr (P.repr e.hom) a) ∧ arr (x.pull hr (P.repr e.hom) a) e.inv x := by
  refine ⟨Em.pull_emit .., (Em.emit_pull_iff ..).mpr ⟨Low.all h .., ?_⟩⟩
  refine (arr_dual' hr ((P.repr e.hom).comp (P.repr e.inv)) x x).mp ?_
  rw [P.dual_comp, P.dual_repr, P.dual_repr, e.hom_inv, ← P.dual_id, arr_dual' hr]
  exact x.emits

theorem transport (e : IsoA X Y) (x : Em G (P.label X)) :
    ∃ y, arr x e.hom y ∧ arr y e.inv x := by
  obtain ⟨_, _, _, h, _⟩ := x.bounded
  exact ⟨_, candidate hr e x _ h⟩

def sys' : ArrowSys (fun X => Em G (P.label X)) where
  arr := arr
  arr_zero x y := by rw [← map_zero (P.dual _ _), arr_dual' hr]; exact emit_zero ..
  arr_add {X Y x y f g} := by
    obtain ⟨f, rfl⟩ := P.dual_surjective _ _ f
    obtain ⟨g, rfl⟩ := P.dual_surjective _ _ g
    rw [← map_add, arr_dual' hr, arr_dual' hr, arr_dual' hr]
    exact Emit.add
  arr_neg {X Y x y f} := by
    obtain ⟨f, rfl⟩ := P.dual_surjective _ _ f
    rw [← map_neg, arr_dual' hr, arr_dual' hr]
    exact Emit.neg
  arr_id {X x y} := by rw [← P.dual_id, arr_dual' hr]; rfl
  arr_seq {X Y Z x y z f g} := by
    obtain ⟨f, rfl⟩ := P.dual_surjective _ _ f
    obtain ⟨g, rfl⟩ := P.dual_surjective _ _ g
    rw [← P.dual_comp, arr_dual' hr, arr_dual' hr, arr_dual' hr]
    exact fun h k => k.trans_approx hr h
  pair := Em.pair
  pair_fst x y := by rw [← P.exact_inl, arr_exact' hr]; exact x.pair_inl y
  pair_snd x y := by rw [← P.exact_inr, arr_exact' hr]; exact x.pair_inr y
  pair_inl x y := by rw [← P.exact_fst, arr_exact' hr]; exact x.pair_fst y
  pair_inr x y := by rw [← P.exact_snd, arr_exact' hr]; exact x.pair_snd y
  tr e x := (transport hr e x).choose
  tr_hom e x := (transport hr e x).choose_spec.1
  tr_inv e x := (transport hr e x).choose_spec.2
  fst {X Y} := Em.ker (.right (P.label X) (P.label Y))
  arr_fst {X Y Z x f z} := by
    obtain ⟨f, rfl⟩ := P.dual_surjective _ _ f
    rw [← P.exact_inl, Plan.exact, ← P.dual_comp, arr_dual' hr, arr_dual' hr]
    exact x.emit_ker_iff (.right (P.label X) (P.label Y)) f.toMap z.state
  ker {X Y} := Em.quot (.right (P.label X) (P.label Y))
  arr_ker {X Y Z x f z} := by
    obtain ⟨f, rfl⟩ := P.dual_surjective _ _ f
    rw [← P.exact_snd, Plan.exact, ← P.dual_comp, arr_dual' hr, arr_dual' hr]
    let p := Flag.right (P.label X) (P.label Y)
    exact ⟨fun h => (x.emit_quot p).trans_approx hr h,
      (p.source_quot _ f.toMap x.state z.state).emit⟩

theorem tr_c (e : IsoA X Y) (t : ℝ) :
    (sys' hr).tr e (Em.c G _ t) = Em.c G _ t :=
  ((sys' hr).tr_eq ..).mpr ⟨emit_anchor _ _ _ le_rfl, emit_anchor _ _ _ le_rfl⟩

theorem dist_tr_le (e : IsoA X Y) (x y : Em G (P.label X)) :
    dist ((sys' hr).tr e x) ((sys' hr).tr e y) ≤ dist x y := by
  obtain ⟨a, _, _, h, _⟩ := (x ⊓ y).bounded
  rw [((sys' hr).tr_eq ..).mpr (candidate hr e x a (h.trans inf_le_left)),
    ((sys' hr).tr_eq ..).mpr (candidate hr e y a (h.trans inf_le_right))]
  exact Em.dist_pull_le ..

theorem dist_tr (e : IsoA X Y) (x y : Em G (P.label X)) :
    dist ((sys' hr).tr e x) ((sys' hr).tr e y) = dist x y :=
  le_antisymm (dist_tr_le ..) (by
    simpa using dist_tr_le hr e.symm ((sys' hr).tr e x) ((sys' hr).tr e y))

theorem rk_tr (e : IsoA X Y) (x : Em G (P.label X)) :
    rk ((sys' hr).tr e x) = rk x := by
  have rule (A : ALab K) (z : Em G A) :
      rk z = (dist z (Em.c G A 0)^2 + dist (Em.c G A 1) (Em.c G A 0)^2 -
        dist z (Em.c G A 1)^2)/2 := by
    rw [Em.rk_eq, lon_eq, Em.c_zero]
    rfl
  rw [rule, rule, ← tr_c hr e, ← tr_c hr e, dist_tr, dist_tr, dist_tr]

def data : EmArrow G P where
  sys := sys' hr
  grading := {
    split := by
      intro X Y x
      rw [add_comm]
      exact (x.rk_quot_add_ker (.right (P.label X) (P.label Y))).symm
    swap := rk_tr hr _
    assoc := rk_tr hr _
  }
  arr_dual := arr_dual' hr
  pair _ _ := rfl
  fst _ := rfl
  ker _ := rfl

end EmArrow

public theorem emSceneProof [EmErrorTheorem] : EmSceneTheorem where
  arrow _ _ _ _ hr := ⟨EmArrow.data hr⟩

end OAI.NumberTheory.Langlands.EN
