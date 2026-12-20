module
public import OAI.NumberTheory.BSD.C03.Transport.PlaceOps
import OAI.NumberTheory.BSD.Cat.Ultra.Limit

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Stage.Obj OAI.NumberTheory.HeckeWeil.AR Function Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.AC

namespace Transport

variable {ι : Type*} {u : Ultrafilter ι}
variable {A : ι → AC} {B : AC} [∀ i, (A i).Tensor] [B.Tensor]
variable (P : Transport u A B)

variable {P} [P.IsOnto]

/-- Monoidality passes to the target. -/
theorem BarePlaceLink.isMonoidal {v : ∀ i, (A i).BarePlace} {w : B.BarePlace}
    [∀ i, (v i).IsMonoidal] (hv : P.BarePlaceLink v w) : w.IsMonoidal := by
  constructor
  intro t x y
  obtain ⟨X,⟨l⟩⟩ := P.lift x
  obtain ⟨Y,⟨m⟩⟩ := P.lift y
  have h := ((l.tens m).tw hv t).form
  have k := ((l.tw hv t).tens m).form
  rw [funext (fun i => BarePlace.IsMonoidal.form_tw_tens (v := v i) t (X i) (Y i))] at h
  exact h.unique k

namespace BarePlaceLink
variable {v : ∀ i, (A i).Place} {w : B.BarePlace}
variable (hv : P.BarePlaceLink (fun i => v i) w) (t : ℝ)
variable {X Y Z : ∀ i, (A i).Bundle} {x y z : B.Bundle}
variable (l : P.Link X x) (m : P.Link Y y)
variable (U : ∀ i, (X i).Cut) (V : ∀ i, (Y i).Cut)

private def trial : (w.R t x).Cut :=
  (l.red hv t).cut (fun i => (v i).spec t (X i) (U i))

omit [P.IsOnto] in
private theorem trial_dlen :
    B.dlen (trial hv t l U) = w.n * max t 0 * len (l.fiber.cut U) := by
  have hlen : Tendsto (fun i => len (U i)) u (𝓝 (len (l.fiber.cut U))) := by
    simpa only [Pi.one_apply, one_mul] using P.limit.tendsto_len (l.fiber.rel_cut U)
  exact tendsto_nhds_unique (P.tendsto_dlen (l.red hv t) _)
    (((hv.tendsto_n.mul_const _).mul hlen).congr (fun i => ((v i).dlen_spec ..).symm))

omit [P.IsOnto] in
private theorem trial_map_le_aux {f : ∀ i, X i ⟶ᵦ Y i} {g : x ⟶ᵦ y} (h : l.relHom m f g)
    (he : ∀ i, (f i).fiber.map (U i) ≤ V i) :
    ((w.red t).map g.obj).map (trial hv t l U) ≤ trial hv t m V :=
  (h.red hv t).sends rfl rfl (fun i => (v i).map_spec_le t (f i) (he i))

private theorem trial_map_le (g : x ⟶ᵦ y)
    (he : g.fiber.map (l.fiber.cut U) ≤ m.fiber.cut V) :
    ((w.red t).map g.obj).map (trial hv t l U) ≤ trial hv t m V := by
  obtain ⟨Z,n,a,b,ha,hb⟩ := l.fraction m g
  let W i := (a i).fiber.comap (U i) ⊓ (b i).fiber.comap (V i)
  have hW : n.fiber.cut W = l.fiber.cut U := by
    refine Eq.trans ((ha.fiber.comap (l.fiber.rel_cut U)).inf
      (hb.fiber.comap (m.fiber.rel_cut V))).eq ?_
    simpa using inf_eq_left.mpr ((g.fiber.gc _ _).mp he)
  have e : trial hv t n W = trial hv t l U := by
    apply B.eq_of_dlen
    · simpa using trial_map_le_aux hv t n l W U ha (fun i => ((a i).fiber.gc _ _).mpr inf_le_left)
    · have zero (D : (w.R t x).Cut) : len D = 0 :=
        le_antisymm (D.len_le_vol.trans_eq (w.vol_R t x)) D.len_nonneg
      rw [zero, zero]
    · rw [trial_dlen, trial_dlen, hW]
  rw [← e]
  exact trial_map_le_aux hv t n m W V hb (fun i => ((b i).fiber.gc _ _).mpr inf_le_right)

private theorem trial_same {Y : ∀ i, (A i).Bundle} (m : P.Link Y x) (V : ∀ i, (Y i).Cut)
    (e : l.fiber.cut U = m.fiber.cut V) : trial hv t l U = trial hv t m V := by
  apply le_antisymm
  · simpa using trial_map_le hv t l m U V x.id (by simp [e])
  · simpa using trial_map_le hv t m l V U x.id (by simp [e])

private theorem spec_exists (x : B.Bundle) (u₀ : x.Cut) :
    ∃ S, ∀ {X} (l : P.Link X x) {U}, l.fiber.relCut U u₀ →
      (l.red hv t).relCut (fun i => (v i).spec t (X i) (U i)) S := by
  obtain ⟨Y,⟨m⟩⟩ := P.lift x
  obtain ⟨V,rfl⟩ := P.ultra.cut_surj m.fiber u₀
  exact ⟨trial hv t m V, fun {_} l {_} r => trial_same hv t l _ m V r⟩

include hv
/-- Construct specialization using a linked family. -/
theorem exists_spec :
    ∃ s : w.Spec, P.PlaceLink v ⟨w,s⟩ := by
  let := hv.isMonoidal
  choose S hS using spec_exists hv
  have htrial (t) {x X} (l : P.Link X x) (U : ∀ i, (X i).Cut) :
      trial hv t l U = S t x (l.fiber.cut U) :=
    hS t x _ l rfl
  refine ⟨⟨inferInstance, S, ?_, ?_, ?_, ?_, ?_⟩, hv, fun t _ x l _ u₀ => hS t x u₀ l⟩
  · intro t x u₀
    obtain ⟨_,⟨l⟩⟩ := P.lift x
    obtain ⟨U,rfl⟩ := P.ultra.cut_surj l.fiber u₀
    rw [← htrial, trial_dlen]
  · intro t x y u₀ v₀ g he
    obtain ⟨_,⟨l⟩⟩ := P.lift x
    obtain ⟨_,⟨m⟩⟩ := P.lift y
    obtain ⟨U,rfl⟩ := P.ultra.cut_surj l.fiber u₀
    obtain ⟨V,rfl⟩ := P.ultra.cut_surj m.fiber v₀
    rw [← htrial, ← htrial]
    exact trial_map_le hv t l m U V g he
  · intro s t h x u₀
    obtain ⟨_,⟨l⟩⟩ := P.lift x
    obtain ⟨U,rfl⟩ := P.ultra.cut_surj l.fiber u₀
    exact ((l.rel_shorter hv h).map (hS t x _ l (l.fiber.rel_cut U))).congr_eq
      (hS s x _ l (l.fiber.rel_cut U)) (fun i => (v i).shorter_spec ..)
  · intro t x y u₀
    obtain ⟨X,⟨l⟩⟩ := P.lift x
    obtain ⟨Y,⟨m⟩⟩ := P.lift y
    obtain ⟨U,rfl⟩ := P.ultra.cut_surj l.fiber u₀
    have r := l.fiber.rel_cut U
    have a : (l.tens m).fiber.relCut (fun i => (Y i).fiber.tensRight.cut (U i))
        (y.fiber.tensRight.cut (l.fiber.cut U)) :=
      ((l.fiber.rel_incl r).tens m.fiber.rel_id).range
    exact (hS t _ _ (l.tens m) a).congr_eq
      (l.rel_cyl m hv t (hS t _ _ l r)) (fun i => (v i).spec_cyl ..)
  · intro t x y u₀ v₀
    obtain ⟨X,⟨l⟩⟩ := P.lift x
    obtain ⟨Y,⟨m⟩⟩ := P.lift y
    obtain ⟨U,rfl⟩ := P.ultra.cut_surj l.fiber u₀
    have r := l.fiber.rel_cut U
    have a : (l.tens m).fiber.relCut (fun i => (Y i).fiber.tensRight.cut (U i))
        (y.fiber.tensRight.cut (l.fiber.cut U)) :=
      ((l.fiber.rel_incl r).tens m.fiber.rel_id).range
    obtain ⟨V,rfl⟩ := P.ultra.cut_surj m.fiber v₀
    have b : (l.tens m).fiber.relCut (fun i => (X i).fiber.tensLeft.cut (V i))
        (x.fiber.tensLeft.cut (m.fiber.cut V)) :=
      (l.fiber.rel_id.tens (m.fiber.rel_incl (m.fiber.rel_cut V))).range
    exact (hS t _ _ (l.tens m) (a.inf b)).congr_eq
      ((hS t _ _ (l.tens m) a).inf (hS t _ _ (l.tens m) b)) (fun i => (v i).spec_rect ..)

end BarePlaceLink

private theorem bare_ext {D : AC} (v w : D.BarePlace)
    (hn : v.n = w.n)
    (h : ∀ t {V} (F : D.Form V), v.shift t F = w.shift t F) : v = w := by
  have e : @ShiftDatum.shift _ v.toShiftDatum = @ShiftDatum.shift _ w.toShiftDatum :=
    funext fun t => funext fun _ => funext (h t)
  rcases v with ⟨⟨⟩,_⟩
  rcases w with ⟨⟨⟩,_⟩
  dsimp at hn e
  cases hn
  cases e
  rfl

theorem BarePlaceLink.unique {v : ∀ i, (A i).BarePlace} {w w' : B.BarePlace}
    (h : P.BarePlaceLink v w) (h' : P.BarePlaceLink v w') : w = w' := by
  apply bare_ext _ _ (tendsto_nhds_unique h.tendsto_n h'.tendsto_n)
  intro t V F
  rw [← F.bundle_form]
  obtain ⟨_,⟨l⟩⟩ := P.lift F.bundle
  exact (l.form.shift h t).unique (l.form.shift h' t)

theorem PlaceLink.unique {v : ∀ i, (A i).Place} {w w' : B.Place}
    (h : P.PlaceLink v w) (h' : P.PlaceLink v w') : w = w' := by
  rcases w with ⟨w,s⟩
  rcases w' with ⟨w',s'⟩
  have e : w = w' := h.bare.unique h'.bare
  subst w'
  have ee : s.spec = s'.spec := by
    funext t x u
    obtain ⟨_,⟨l⟩⟩ := P.lift x
    obtain ⟨U,rfl⟩ := P.ultra.cut_surj l.fiber u
    exact (h.spec t l (l.fiber.rel_cut U)).unique (h'.spec t l (l.fiber.rel_cut U))
  cases s
  cases s'
  cases ee
  rfl

end Transport
end OAI.NumberTheory.BSD.AC
