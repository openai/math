module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Script
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.ContactEngineEngine

/-!
# Convergence of stage scores
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox


namespace Stage

open Filter _root_.Topology

variable {K : Type} [TopologicalSpace K] [MeasurableSpace K] {I C : Type}
    {Ω : Type} {l : Filter Ω} {Y : Ω → Stage K I C} {X : Stage K I C}

def Limit (l : Filter Ω) (Y : Ω → Stage K I C) (X : Stage K I C) :=
  ∀ a, Tendsto (fun n => (Y n).score a) l (𝓝 (X.score a))

namespace Limit

variable (h : Limit l Y X)
include h

lemma gaps (x y) :
    Tendsto (fun n => gap ((Y n).read x) ((Y n).read y)) l (𝓝 (gap (X.read x) (X.read y))) :=
  (h x).sub (h (x ⊓ y))

lemma also (Z) (e : ∀ x, Tendsto (fun n => (Z n).score x - (Y n).score x) l (𝓝 0)) :
    Limit l Z X := by
  intro x
  simpa using (e x).add (h x)

variable [l.NeBot]

lemma le (x y) (b : ∀ n, (Y n).read x ≤ (Y n).read y) :
    X.read x ≤ X.read y :=
  gap_nonpos.mp (le_of_tendsto' (h.gaps x y) fun n => gap_nonpos.mpr (b n))

lemma compl (x y) (b : ∀ n, IsCompl ((Y n).read x) ((Y n).read y)) :
    IsCompl (X.read x) (X.read y) :=
  ⟨disjoint_iff_inf_le.mpr (h.le (x ⊓ y) .bot fun n => (b n).inf_eq_bot.le),
    codisjoint_iff_le_sup.mpr (h.le .top (x ⊔ y) fun n => (b n).sup_eq_top.ge)⟩

lemma rank (x) {r} (b : ∀ n, (Y n).score x = r) : X.score x = r :=
  tendsto_nhds_unique (h x) (tendsto_const_nhds.congr fun n => (b n).symm)

lemma product (x y) (b : ∀ n, (Y n).score (x ⊓ y) = (Y n).score x * (Y n).score y) :
    X.score (x ⊓ y) = X.score x * X.score y :=
  tendsto_nhds_unique (h _) (((h _).mul (h _)).congr fun n => (b n).symm)

lemma slice [Fintype I] {Y' X'} (h' : Limit l Y' X')
    {u w : Shape I} {R : u.Slice w} (b : ∀ n, (Y n).SliceScores (Y' n) R) :
    X.SliceScores X' R :=
  fun x y => tendsto_nhds_unique ((h'.gaps ..).const_mul _)
    (((h.gaps x y).const_mul _).congr fun n => (b n x y).symm)

variable [Group K] [BorelSpace K] [IsTopologicalGroup K]

lemma pad {J D : Type} {X' : Stage K J D} {Y'} (h' : Limit l Y' X') {f g a}
    (b : ∀ n, (Y n).PadScores (Y' n) f g a) :
    X.PadScores X' f g a :=
  fun x => tendsto_nhds_unique (h x) ((h' _).congr fun n => (b n x).symm)

lemma basic [CompactSpace K] {w v} (b : ∀ n, (Y n).Basic w v) : X.Basic w v where
  zero := h.rank .bot fun n => (b n).zero
  one := h.rank .top fun n => (b n).one
  mono_axis i := fun _ _ e => h.le (.axis ..) (.axis ..) fun n => (b n).mono_axis i e
  rk_axis i t := h.rank (.axis i t) fun n => (b n).rk_axis ..
  rk_rail c p a ha le := h.rank (.rail c p a) fun n => (b n).rk_rail _ _ _ ha le
  rk_packet i c A le := h.rank (.packet i c A) fun n => (b n).rk_packet _ _ _ le
  compl i c A le p := h.compl (.packet i c A) (.rail c p _) fun n => (b n).compl i c A le p
  compl_rail c a z ha hz he := h.compl (.rail c _ a) (.rail c _ z) fun n =>
    (b n).compl_rail c a z ha hz he
  mono_packet i c _ _ le hf := h.le (.packet i c _) (.packet i c _) fun n =>
    (b n).mono_packet i c le hf
  product ds dt _ _ hx hy := by
    obtain ⟨_,x,rfl⟩ := hx.script
    obtain ⟨_,y,rfl⟩ := hy.script
    exact h.product _ _ fun n => (b n).product ds dt ((Y n).built_read x) ((Y n).built_read y)
  shared i c A ha g hg := h.product (.packet i c A) (.lit g) fun n =>
    (b n).shared i c A ha g hg

end Limit

private def Readable (x : (Z : Stage K I C) → Z.L) :=
  ∃ a, ∀ Z, x Z = Z.read a

private lemma Readable.inf {x y : (Z : Stage K I C) → Z.L} (hx : Readable x) (hy : Readable y) :
    Readable (fun Z => x Z ⊓ y Z) :=
  let ⟨a,ha⟩ := hx
  let ⟨b,hb⟩ := hy
  ⟨a ⊓ b,fun Z => by dsimp only;rw [ha,hb];rfl⟩

private lemma Readable.meet {ι : Type} {f : (Z : Stage K I C) → ι → Z.L}
    {s : Finset ι} (hf : ∀ i, Readable (fun Z => f Z i)) :
    Readable (fun Z => s.inf (f Z)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨.top,fun _ => rfl⟩
  | insert _ _ _ ih => simp only [Finset.inf_insert];exact (hf _).inf ih

private lemma Readable.sup {x y : (Z : Stage K I C) → Z.L} (hx : Readable x) (hy : Readable y) :
    Readable (fun Z => x Z ⊔ y Z) :=
  let ⟨a,ha⟩ := hx
  let ⟨b,hb⟩ := hy
  ⟨a ⊔ b,fun Z => by dsimp only;rw [ha,hb];rfl⟩

private lemma Readable.join {ι : Type} {f : (Z : Stage K I C) → ι → Z.L}
    {s : Finset ι} (hf : ∀ i, Readable (fun Z => f Z i)) :
    Readable (fun Z => s.sup (f Z)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨.bot,fun _ => rfl⟩
  | insert _ _ _ ih => simp only [Finset.sup_insert];exact (hf _).sup ih

private lemma pass [l.NeBot] (h : Limit l Y X)
    {s : Set ℝ} {M H : ℝ} (d : (Z : Stage K I C) → Z.L)
    (u p q : (Z : Stage K I C) → ℝ → Z.L) (hd : Readable d)
    (hu : ∀ t, Readable (fun Z => u Z t)) (hp : ∀ t, Readable (fun Z => p Z t))
    (hq : ∀ t, Readable (fun Z => q Z t)) :
    let test Z := Glued s M (gap (d Z) ⊥ / H) (fun a b => gap (p Z a) (u Z b))
      (fun a b => gap (q Z a) (u Z b)) (fun a b => gap (p Z a) (q Z b))
    (∀ n, test (Y n)) → test X := by
  dsimp only
  intro b
  have ga {x y} (hx : Readable x) (hy : Readable y) :
      Tendsto (fun n => gap (x (Y n)) (y (Y n))) l (𝓝 (gap (x X) (y X))) := by
    obtain ⟨_,ex⟩ := hx
    obtain ⟨_,ey⟩ := hy
    simp_rw [ex,ey]
    exact h.gaps ..
  exact Glued.limit (.of_forall b)
    ((ga (y := fun _ => ⊥) hd ⟨.bot,fun _ => rfl⟩).div_const _)
    (fun t s => ga (hp t) (hu s))
    (fun t s => ga (hq t) (hu s))
    (fun t s => ga (hp t) (hq s))

lemma Limit.glues [l.NeBot] [Group K] [BorelSpace K] [IsTopologicalGroup K] [CompactSpace K]
    [Fintype I] {D : Type} [Fintype D] (h : Limit l Y X)
    {P : Deck K I C D} {m M i j} (b : ∀ n, (Y n).Glues P m M i j) :
    X.Glues P m M i j := by
  let ax (Z : Stage K I C) i t := Z.mask P ⊓ Z.axis i t
  have mask : Readable (fun Z => Z.mask P) := by
    unfold Stage.mask
    exact .meet fun _ => ⟨.rail ..,fun _ => rfl⟩
  have axis i t : Readable (fun Z => ax Z i t) :=
    mask.inf ⟨.axis i t,fun _ => rfl⟩
  have base t : Readable (fun Z => m.base (ax Z) t) := by
    unfold Menu.base Menu.flag
    exact .join fun _ => .inf (.meet fun _ => axis ..) (axis ..)
  have move {x : (Z : Stage K I C) → Z.L} (hx : Readable x) i :
      Readable (fun Z => Z.run P i (x Z)) := by
    unfold run
    induction i with
    | nil => exact hx
    | cons d i ih =>
      simp only [List.foldr_cons]
      exact .inf ⟨.rail ..,fun _ => rfl⟩
        (.sup ⟨.packet ..,fun _ => rfl⟩
          (.inf ⟨.packet ..,fun _ => rfl⟩ (.sup ⟨.rail ..,fun _ => rfl⟩ ih)))
  have clip i t : Readable (fun Z => m.clip (ax Z) M (Z.run P i) t) :=
    (move (base _) _).sup (base _)
  exact pass (s := m.inside M) (M := M) (H := m.H) h (fun Z => Z.mask P)
    (fun Z => m.base (ax Z)) (fun Z => m.clip (ax Z) M (Z.run P i))
    (fun Z => m.clip (ax Z) M (Z.run P j)) mask base (clip i) (clip j) b

end Stage

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
