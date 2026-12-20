module
public import OAI.NumberTheory.BSD.C11.G.ColumnEnergy
public import OAI.NumberTheory.BSD.C11.G.Start
public import OAI.NumberTheory.BSD.C11.G.Analysis.Spec
import OAI.NumberTheory.BSD.C11.G.SceneLight
import OAI.NumberTheory.BSD.C11.G.Balance
import OAI.NumberTheory.BSD.C11.Mural.Degree
import OAI.NumberTheory.BSD.Prob.Energy.Area

/-! # From columns to a deck -/

noncomputable section
namespace OAI.NumberTheory.BSD.C11.G
open HeckeWeil.AR ShaFiniteness Stage Obj Paints MatrixDegree Plane Filter Topology

variable {β : Set.Ioc (0 : ℝ) 1} {flip : Bool}
variable {J : Type} [Fintype J]
variable {b : Wiring} {r : ℕ}

section

variable {C : Stage} {I : Type} [PartialOrder I] [Fintype I] {W V : C.Obj}

lemma tracks_hit (m : Mural I W V)
    {S T : Type} [Finite S] [Finite T] (f : T → Option S) :
    (m.cp S).Tracks (m.cp T) id (hit W f) (hit V f) := by
  unfold hit Mural.cp
  refine Mural.tracks_pi (fun j => ?_)
  cases f j
  · exact .zero
  · exact Mural.tracks_eval (fun _ => m) _

variable [C.Full]

lemma grades_copies {m : Mural I W V}
    {D : QColumn (J × Fin 2) W} {E : QColumn (J × Fin 2) V}
    (h : D.Grades E m 0) (β : Set.Ioc (0 : ℝ) 1) (S : Type) [Finite S] :
    Grades ((D.copies S).plane β) ((E.copies S).plane β) (m.cp S) := by
  have col : m.Columns (.copies W S) (.copies V S) (.refl _) (m.cp S) :=
    fun i x y => m.ink_cp i x y
  have hg : (D.copies S).Grades (E.copies S) (m.cp S) 0 := h.columns col
  intro R hR
  have hs := sw_nonneg β hR
  have hp := monoPush_nonneg β (lens J) hs
  simp only [pp, QDegree.plane, view_rebase _ _ hs, QDegree.view_real _ hp]
  have g := hg.scalar _ (QHerm.wash_nonneg hp)
  simp only [Pi.zero_apply, inner_zero_left] at g
  exact g

lemma dominates {d : Degree W.Cut} {e : Degree V.Cut}
    {m : Mural I W V} (g : d.Grades e m 0) :
    d.call ≤ e.call ∧ d.put ≤ e.put := by
  have h t : d.call t ≤ e.call t := by
    apply d.call_le
    intro x hx
    rw [← m.len_linear x]
    exact (sub_le_sub (g.d_le_linear hx) le_rfl).trans (e.le_call (g.reg_linear hx) t)
  refine ⟨h, fun t => ?_⟩
  have top : e.d ⊤ = d.d ⊤ := by simpa using g.d_top
  have vol : total W.Cut = total V.Cut := m.vol_eq
  rw [d.put_eq, e.put_eq, top, vol]
  exact add_le_add (sub_le_sub (h _) le_rfl) le_rfl

namespace Seed

def platform {D : QColumn (J × Fin 2) W} (a : Seed b r D) (m : Mural I W V)
    (E : QColumn (J × Fin 2) V) (e : ℕ → (twoInk β).Euler) (flip : Bool) :
    Platform β (C.copies b.All V) where
  D := (E.copies b.All).plane β
  mark i j := (b.put V i j).map ((m.cp _).linear (a.f.mark i j))
  cross i j := hit V (b.crossKey i j)
  H := C.copies (Fin r) W
  pre := ((D.copies (Fin r)).plane β).pp (A flip)
  middle := e r
  both := e (Nat.card (b.All ⊕ Fin r))

variable {D : QColumn (J × Fin 2) W} (a : Seed b r D) {m : Mural I W V}
variable {E : QColumn (J × Fin 2) V} {e : ℕ → (twoInk β).Euler} (h : Fuel m D E e)

lemma linear_mark (m : Mural I W V) (i j) :
    (m.cp b.All).linear (a.present.mark i j) =
    (b.put V i j).map ((m.cp _).linear (a.f.mark i j)) := by
  rw [a.mark]
  have k : (m.cp _).Tracks (m.cp _) id (b.put W i j) (b.put V i j) :=
    tracks_hit m _
  symm
  apply eq_of_len_eq (k.map_linear _)
  rw [Hom.len_map_of_injective (b.put_injective ..), Mural.len_linear, Mural.len_linear,
    Hom.len_map_of_injective (b.put_injective ..)]

include h

lemma ready [TrialStep] : (a.platform m E e flip).Ready flip := by
  let s := Sheet.copies W b.All
  let t := Sheet.copies W (Fin r)
  have k := a.graph_zero β (h.top t)
  apply TrialStep.ready (m := m.cp b.All)
  refine {
    base := (D.d s).plane β
    mid := (D.d t).plane β
    old := (D.d (s.pair t)).plane β
    pair := D.plane_pair β s t
    mid_ei := ?_
    old_ei := h.old (s.pair t)
    pre := rfl
    attains := h.attains t _
    zero := (D.d t).plane_of_zero β (h.top t)
    grade := grades_copies h.grade β _
    fin := (h.fresh (.copies V b.All)).finite (sw_nonneg β (A_pd flip).nonneg)
    P := a.present
    mark := a.linear_mark m
    cross := fun _ _ => tracks_hit m _
    reg := fun i j => (k i j).1
    good := fun i j => (k i j).2.ge
  }
  have hx := h.old t
  rw [show Nat.card t.idx = r from Nat.card_fin r] at hx
  exact hx

lemma pre_dom :
    let u := ((E.copies (Fin r)).plane β).pp (A flip)
    let v := (a.platform m E e flip).pre
    v.call ≤ u.call ∧ v.put ≤ u.put :=
  dominates (grades_copies h.grade β _ _ (A_pd flip).nonneg)

end Seed
end

lemma link_hit {C : ℕ → Stage} {B : Stage} {t : Transport C B}
    {V : ∀ n, (C n).Obj} {X : B.Obj} (l : t.Link V X)
    {S T : Type} [Finite S] [Finite T] (f : T → Option S) :
    (cpLink l S).relHom (cpLink l T) (fun n => hit (V n) f) (hit X f) := by
  apply (cpLink l S).rel_pi_of (fun _ : T => l)
  intro j
  simp only [eval_hit]
  cases f j
  · exact (cpLink l S).rel_zero _
  · exact Transport.Link.rel_eval (fun _ : S => l) _

namespace Station

variable {u : Ultrafilter ℕ}
    {C : ℕ → Stage} [∀ n, (C n).Full] {B : Stage} [B.Full]
    {t : Transport C B} [t.Exact]
    {I : ℕ → Type} [∀ n, PartialOrder (I n)] [∀ n, Fintype (I n)]
    {W V : ∀ n, (C n).Obj} {X : B.Obj}
    {h : t.Ultra u} {l : t.Link V X} {m : ∀ n, Mural (I n) (W n) (V n)}
    {D : ∀ n, QColumn (J × Fin 2) (W n)}
    {E : ∀ n, QColumn (J × Fin 2) (V n)} {F : QColumn (J × Fin 2) X}
    {e : ℕ → ℕ → (twoInk β).Euler} {g : ℕ → (twoInk β).Euler}
    (hS : Station h l m D E F e g)
    (a : ∀ n, Seed b r (D n)) (s : Scene b r F flip)
    (mark : ∀ i j, (cpLink l (b.I i j)).relCut
      (fun n => ((m n).cp _).linear ((a n).f.mark i j)) (s.f.mark i j))

include hS

lemma bound (K : Type) [Finite K] {S} (hS' : 0 ≤ S) :
    ∃ c, ∀ᶠ n in (u : Filter ℕ), ((((E n).copies K).plane β).pp S).Bound c := by
  let hp := sw_nonneg β hS'
  let hp' := monoPush_nonneg β (lens J) hp
  have lj := hS.limit K
  obtain ⟨c, hc⟩ := lj.bdd_energy ‖monoPush β (lens J) (sw β S)‖
  refine ⟨c, ?_⟩
  filter_upwards [hc, lj.eventually_finite_view] with n hn fn
  rw [pp, QDegree.plane, view_rebase _ _ hp, Degree.bound_iff]
  exact ⟨fn _ hp', hn _ hp' le_rfl⟩

lemma fit (K : Type) [Finite K] :
    Fit u (fun n => ((E n).copies K).plane β) (g (Nat.card K)) where
  ei := ⟨_, hS.euler (Nat.card K), .of_forall fun n => (hS.fuel n).fresh (.copies (V n) K)⟩
  bdd := by
    obtain ⟨c, hc⟩ := hS.bound K (A_pd false).nonneg
    refine ⟨_, sw_pd β (A_pd false), c, hc.mono fun n hn => ?_⟩
    rw [← pp]
    exact hn.energy_le

variable [LimitAPI] [UFree u]

lemma plane_limit (K : Type) [Finite K] :
    ∃ d, IsLimit ((cpLink l K).rLim h) (fun n => ((E n).copies K).plane β) d ∧
      ∀ x, Agrees ((F.copies K).probe (broadcast J x)) (d.pp (Herm.outer x)) := by
  obtain ⟨d, lim⟩ := LimitAPI.exists_limit (R := (cpLink l K).rLim h) (hS.fit K)
  refine ⟨d, lim, fun x => ?_⟩
  rw [← (F.copies K).plane_outer β, pp, pp, QDegree.plane]
  exact agrees_rebase (hS.limit K) lim (sw_nonneg β (outer_nonneg x))

variable [TrialStep]
include mark

lemma deck :
    ∃ d, Deck h (cpLink l b.All)
      (fun n => (a n).platform (m n) (E n) (e n) flip)
      d s.present flip (g r) ∧
      ∀ x, Agrees ((F.copies b.All).probe (broadcast J x)) (d.pp (Herm.outer x)) := by
  obtain ⟨d, lim, ag⟩ := hS.plane_limit b.All
  refine ⟨d, {
    limit := lim
    vol := ?_
    mark := ?_
    cross := ?_
    accord := s.accord ag
    ready := fun n => (a n).ready (hS.fuel n)
    middle := hS.euler r
    both := ⟨_, hS.euler (Nat.card (b.All ⊕ Fin r))⟩
    bound := ?_
    safe := (hS.safe (Fin r) flip).mono_call_put (.of_forall fun n =>
      (a n).pre_dom (hS.fuel n))
  }, ag⟩
  · refine tendsto_const_nhds.congr (fun n => ?_)
    change s.Y.vol = ((C n).copies (Fin r) (W n)).vol
    simp [s.vol, copies, vol_pi, (hS.fuel n).vol]
  · intro i j
    rw [s.mark]
    exact (link_hit l (b.putKey i j)).map (mark i j)
  · intro i j
    rw [s.cross]
    exact link_hit l _
  · obtain ⟨c, hc⟩ := hS.bound (Fin r) (A_pd flip).nonneg
    refine ⟨c, hc.mono fun n hn => ?_⟩
    obtain ⟨c', p'⟩ := (a n).pre_dom (hS.fuel n) (flip := flip)
    exact hn.of_call_le c' p'

end Station

public theorem columnEnergy [LimitAPI] [TrialStep] [MidEnergy] : ColumnEnergy where
  balanced hs _ _ _ a s mark _ _ _ _ score size := by
    obtain ⟨d, c, ag⟩ := hs.deck a s mark
    exact c.balanced ⟨_, rfl, s.resolved ag score⟩ size

end OAI.NumberTheory.BSD.C11.G
