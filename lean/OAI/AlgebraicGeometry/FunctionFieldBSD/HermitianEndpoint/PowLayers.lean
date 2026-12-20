module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.IterExt
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.CutFiltration
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Functorial

/-! Positive thickness layer induction. -/

@[expose] public section

open _root_.AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.ModSh
variable {X Y : Scheme.{0}}

theorem ShortExact.fwd_closed {A B C : X.Mod} {u : A.Hom B} {v : B.Hom C}
    (e : ShortExact u v) {f : X ⟶ Y} (hf : Topology.IsClosedEmbedding f) :
    ShortExact (u.fwd f) (v.fwd f) := by
  have stalk (M : X.Mod) :=
    (Map.isPush_iff_isClosedEmbedding hf).mp (M.isPush_counit f)
  constructor <;> intro y <;> by_cases hy : y ∈ Set.range f
  · obtain ⟨x, rfl⟩ := hy
    intro a b h
    apply ((stalk A).1 x).1
    apply e.inj x
    rw [← u.counit_fwd, ← u.counit_fwd, h]
  · exact fun _ _ _ => (stalk A).2 y hy |>.allEq _ _
  · obtain ⟨x, rfl⟩ := hy
    apply (AddMonoidHom.exact_iff_of_surjective_of_bijective_of_injective
      (u.fwd f _).toAddMonoidHom (v.fwd f _).toAddMonoidHom
      (u x).toAddMonoidHom (v x).toAddMonoidHom
      (A.counit f x).toAddMonoidHom (B.counit f x).toAddMonoidHom (C.counit f x).toAddMonoidHom
      (AddMonoidHom.ext (u.counit_fwd f x)).symm
      (AddMonoidHom.ext (v.counit_fwd f x)).symm
      ((stalk A).1 x).2 ((stalk B).1 x) ((stalk C).1 x).1).mpr
    exact e.exact x
  · exact fun _ => ⟨fun _ => ⟨0, (stalk B).2 y hy |>.allEq _ _⟩, fun _ => (stalk C).2 y hy |>.allEq _ _⟩
  · obtain ⟨x, rfl⟩ := hy
    intro c
    obtain ⟨b, h⟩ := ((e.surj x).comp ((stalk B).1 x).2) (C.counit f x c)
    exact ⟨b, ((stalk C).1 x).1 ((v.counit_fwd ..).trans h)⟩
  · exact fun _ => ⟨0, (stalk C).2 y hy |>.allEq _ _⟩

lemma IterExt.fwd_closed {L M : X.Mod} {n : ℕ} (h : IterExt L n M)
    {f : X ⟶ Y} (hf : Topology.IsClosedEmbedding f) :
    IterExt (L.fwd f) n (M.fwd f) := by
  induction h with
  | one e => exact .one (e.fwd f)
  | add s _ _ ih jh => exact .add (s.fwd_closed hf) ih jh

variable {M : X.Mod} {s : X.Raw} {d : ℕ} {L : X.Line} {i : Y ⟶ X}

lemma PowFlat.layer_induction (h : M.PowFlat s d) (hd : 0 < d) (hs : L.Reg s)
    (hi : i.IsHypersurface s)
    (P : ℕ → X.Mod → Prop)
    (equiv : ∀ {n} {A B : X.Mod}, A.Equiv B → P n A → P n B)
    (ext : ∀ {a b} {A B C : X.Mod} {u : A.Hom B} {v : B.Hom C},
      ShortExact u v → P a A → P b C → P (a + b) B)
    (layer : ∀ k : ℕ, k < d →
      P 1 (((M.pb i).twist (i.lineMap L ^ (-(k:ℤ)))).fwd i)) :
    P d M := by
  suffices ∀ a ≤ d, a < d → P (d-a) (M.cutSub (s^a)).mod by
    apply equiv (Sub.topEquiv M)
    simpa [cutSub_one] using this 0 hd.le hd
  intro a ha
  induction ha using Nat.decreasingInduction with
  | self => intro h; omega
  | of_succ a ha ih =>
    intro ha'
    obtain ⟨w, hw⟩ := h.shortExact_layer hs hi (M.isBC_unit i) ha'
    by_cases e : a + 1=d
    · rw [show d-a=1 by omega]
      refine equiv (Equiv.ofBijective w ?_).symm (layer a ha')
      intro x
      refine ⟨(LinearMap.injective_iff_eq_zero_of_exact (hw.exact x)).mpr ?_, hw.surj x⟩
      have : Subsingleton ((M.cutSub (s^(a + 1))).mod x) := by
        rw [e, h.cutSub_last]
        change Subsingleton ((⊥ : M.Sub).stalk x)
        rw [Sub.bot_stalk]
        infer_instance
      exact Subsingleton.elim _ _
    · rw [show d-a=d-(a + 1) + 1 by omega]
      exact ext hw (ih (by omega)) (layer a ha')

lemma PowFlat.iterExt (h : M.PowFlat s d) (hd : 0 < d) (hs : (1 : X.Line).Reg s)
    (hi : i.IsHypersurface s) :
    IterExt ((M.pb i).fwd i) d M :=
  h.layer_induction hd hs hi _
    (fun e a => a.equiv e)
    IterExt.add
    (fun _ _ => by rw [map_one, one_zpow, twist_one]; exact .refl _)

end OAI.NumberTheory.Transcendence.ModSh
