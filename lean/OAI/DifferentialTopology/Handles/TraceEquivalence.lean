module

public import OAI.DifferentialTopology.Handles.SurgeryTraces
public import OAI.DifferentialTopology.Handles.FinitePieces
public import OAI.DifferentialTopology.Handles.ConeExtension

/-! Comparison of traces assembled from attachment pieces and an exterior cylinder. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {L R X Y Z K A V V' : Type}
 [TopologicalSpace L] [CompactSpace L] [T2Space L]
 [TopologicalSpace R] [CompactSpace R] [T2Space R]
 [TopologicalSpace X] [CompactSpace X] [T2Space X]
 [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
 [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
 [TopologicalSpace K] [CompactSpace K] [T2Space K]
 [TopologicalSpace A] [CompactSpace A] [T2Space A]
 [TopologicalSpace V] [CompactSpace V] [T2Space V]
 [TopologicalSpace V'] [CompactSpace V'] [T2Space V']

def ThickenedTrace (l : L → X) (r : R → Y) (i : A → X) (j : A → Y)
    (ka : K → A)
    (m : L → V) (n : R → V) (h : K × timeParameter → V)
    (s : Trace X Y) :=
  ∃ (W : CompactHausdorff) (p : X → W) (q : Y → W)
    (b : A × timeParameter → W) (k : V → W)
    (u : ContinuousInjection p) (v : ContinuousInjection q),
    CompactPushout (Prod.map ka id) h b k ∧
    (∀ x, p (l x) = k (m x)) ∧ (∀ x, q (r x) = k (n x)) ∧
    (∀ x, p (i x) = b (x, 0)) ∧ (∀ x, q (j x) = b (x, 1)) ∧
    u.trace v = s

variable {l : L → X} {r : R → Y} {f : L → Z} {g : R → Z}
  {kl : K → L} {kr : K → R} {ka : K → A} {i : A → X} {j : A → Y}
  {m : L → V} {n : R → V} {h : K × timeParameter → V}
  {m' : L → V'} {n' : R → V'} {h' : K × timeParameter → V'}
  {s t : Trace X Y}

abbrev reverseCylinder (K : Type) := Prod.map (id : K → K) unitInterval.symm

omit [TopologicalSpace L] [CompactSpace L] [T2Space L] [TopologicalSpace R] [CompactSpace R]
    [T2Space R] [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] [CompactSpace K]
    [T2Space K] [CompactSpace A] [T2Space A] [CompactSpace V] [T2Space V] in
lemma ThickenedTrace.swap (e : ThickenedTrace l r i j ka m n h s) :
    ThickenedTrace r l j i ka n m (h ∘ reverseCylinder K) s.reverse := by
  obtain ⟨W, p, q, b, k, u, v, a, u1, v1, u2, v2, rfl⟩ := e
  refine ⟨W, q, p, b ∘ reverseCylinder A, k, v, u,?_, v1, u1,?_,?_, rfl⟩
  · exact a.iso ((Homeomorph.refl A).prodCongr unitInterval.symmHomeomorph) (.refl _)
      ((Homeomorph.refl K).prodCongr unitInterval.symmHomeomorph) (fun _ => rfl) (fun _ => rfl)
  · simp [v2, reverseCylinder]
  simp [u2, reverseCylinder]

omit [TopologicalSpace L] [CompactSpace L] [T2Space L] [TopologicalSpace R] [CompactSpace R]
    [T2Space R] [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] [CompactSpace K]
    [T2Space K] [T2Space A] [T2Space V] [CompactSpace V'] [T2Space V'] in
lemma ThickenedTrace.compare
    (a : ThickenedTrace l r i j ka m n h s)
    (b : ThickenedTrace l r i j ka m' n' h' t)
    (p : JointlySurjective l i) (q : JointlySurjective r j)
    (d : V ≃ₜ V') (dl : ∀ x, d (m x) = m' x) (dr : ∀ x, d (n x) = n' x)
    (ds : ∀ x, d (h x) = h' x) :
    s = t := by
  obtain ⟨W, u, v, x, y, hu, hv, e, l0, r0, a0, b0, rfl⟩ := a
  obtain ⟨W', u', v', x', y', hu', hv', e', l1, r1, a1, b1, rfl⟩ := b
  obtain ⟨g, c, f⟩ := e.compare (e'.iso (.refl _) d (.refl _) (fun _ => rfl) ds)
  apply trace_iff.mpr
  refine ⟨g,?_,?_⟩
  · intro z
    rcases p z with ⟨k, rfl⟩|⟨k, rfl⟩
    · simp [l0, l1, f, dl]
    · simp [a0, a1, c]
  · intro z
    rcases q z with ⟨k, rfl⟩|⟨k, rfl⟩
    · simp [r0, r1, f, dr]
    · simp [b0, b1, c]

omit [CompactSpace R] [T2Space R] [CompactSpace Y] [T2Space Y] [T2Space K] [T2Space L]
    [CompactSpace K] [CompactSpace A] [T2Space A] [CompactSpace V] in
lemma IsSurgeryTrace.thickenedTrace
    (a : CompactPushout kl ka l i)
    (e : IsSurgeryTrace l r f g (HasCommonPreimage i j) s)
    {u : L × timeParameter → V} {v : Z → V}
    (b : CompactPushout (cylinderSlice L 1) f u v) :
    ThickenedTrace l r i j ka
      (u ∘ cylinderSlice L 0) (v ∘ g) (u ∘ Prod.map kl id) s.withCylinder := by
  obtain ⟨Q, p, q, d, c, y, z, rfl⟩ := e
  obtain ⟨W, h1, h2, h⟩ := exists_compactPushout (a.leftInjection.join (cylinderSlice_continuousInjection X 1)) b.rightInterface
  obtain ⟨t, w, w1, w2⟩ := (CompactPushout.trivial (cylinderSlice_continuousInjection X 1)).assoc h c
  obtain ⟨k, x, x1, x2⟩ :=
    (a.swap.expand timeParameter).assoc
      (show CompactPushout (Prod.map l id ∘ cylinderSlice L 1) f h1 h2 from h) b
  replace w : CompactPushout (cylinderSlice X 1) p h1 t := w
  rw [Trace.withCylinder, cylinderTrace, compose_via_pushout w]
  refine ⟨W, h1 ∘ cylinderSlice X 0, t ∘ q, h1 ∘ Prod.map i id, k,
    (cylinderSlice_continuousInjection X 0).join w.leftInjection, y.leftInjection.join w.rightInjection, x,?_,?_, fun _ => rfl,?_, rfl⟩
  · simp [x1, cylinderSlice]
  · simp [x2, y.eqn, w2]
  · intro m
    have d0 := (z _ _).mpr (show HasCommonPreimage i j (i m) (j m) from ⟨m, rfl, rfl⟩)
    simp [← d0, w1, cylinderSlice]

end DifferentialTopology.Handles

end
end
end OAI

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X Y A : Type}
 [TopologicalSpace X] [CompactSpace X] [T2Space X]
 [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
 [TopologicalSpace A] [CompactSpace A] [T2Space A]

variable {I : Type} {K L R Z V T : I → Type}
 [∀ i, TopologicalSpace (K i)]
 [∀ i, TopologicalSpace (L i)]
 [∀ i, TopologicalSpace (R i)]
 [∀ i, TopologicalSpace (Z i)]
 [∀ i, TopologicalSpace (V i)]
 [∀ i, TopologicalSpace (T i)]
variable [Finite I]
 [∀ i, CompactSpace (K i)] [∀ i, T2Space (K i)]
 [∀ i, CompactSpace (L i)] [∀ i, T2Space (L i)]
 [∀ i, CompactSpace (R i)] [∀ i, T2Space (R i)]
 [∀ i, CompactSpace (Z i)] [∀ i, T2Space (Z i)]
 [∀ i, CompactSpace (V i)] [∀ i, T2Space (V i)]
 [∀ i, CompactSpace (T i)] [∀ i, T2Space (T i)]

variable {l : Sigma L → X} {r : Sigma R → Y}
  {d : Sigma K → A} {i : A → X} {j : A → Y}
  {f : ∀ s, L s → Z s} {g : ∀ s, R s → Z s}
  {a : ∀ s, K s → L s} {b : ∀ s, K s → R s}
  {u : Trace X Y}

abbrev sigmaCollar {L Z : I → Type} (m : ∀ h, L h × timeParameter → Z h)
    (x : Sigma L × timeParameter) : Sigma Z :=
  ⟨x.1.1, m x.1.1 (x.1.2, x.2)⟩

omit [Finite I] [∀ (i : I), CompactSpace (L i)] [∀ (i : I), T2Space (L i)] [∀ (i : I),
    CompactSpace (Z i)] [∀ (i : I), T2Space (Z i)] [∀ (i : I), CompactSpace (V i)] [∀ (i : I),
    T2Space (V i)] in
lemma pushout_sigmaCollar {m : ∀ s, L s × timeParameter → V s} {n : ∀ s, Z s → V s}
    (v : ∀ s, CompactPushout (cylinderSlice (L s) 1) (f s) (m s) (n s)) :
    CompactPushout (cylinderSlice (Sigma L) 1) (sigmaMap f) (sigmaCollar m) (sigmaMap n) :=
  (CompactPushout.sigmaMap v).iso Homeomorph.sigmaProdDistrib (.refl _) (.refl _)
    (a := cylinderSlice (Sigma L) 1) (fun _ => rfl) (fun _ => rfl)

omit [T2Space A] [∀ (i : I), T2Space (K i)] [∀ (i : I), T2Space (L i)] [∀ (i : I), T2Space (R i)]
    [∀ (i : I), CompactSpace (T i)] in
lemma commutesWithCylinder
    {m : ∀ s, L s × timeParameter → V s} {n : ∀ s, Z s → V s}
    {p : ∀ s, R s × timeParameter → T s} {q : ∀ s, Z s → T s}
    (ax : CompactPushout (sigmaMap a) d l i) (bx : CompactPushout (sigmaMap b) d r j)
    (e : IsSurgeryTrace l r (sigmaMap f) (sigmaMap g) (HasCommonPreimage i j) u)
    (v : ∀ s, CompactPushout (cylinderSlice (L s) 1) (f s) (m s) (n s))
    (w : ∀ s, CompactPushout (cylinderSlice (R s) 1) (g s) (p s) (q s))
    (cv : ∀ s, BoundaryGluing (a s) (b s) (m s ∘ cylinderSlice _ 0)
      (n s ∘ g s) (m s ∘ Prod.map (a s) id))
    (cw : ∀ s, BoundaryGluing (a s) (b s) (q s ∘ f s)
      (p s ∘ cylinderSlice _ 0) (p s ∘ Prod.map (b s) unitInterval.symm)) :
    CommutesWithCylinder u := by
  have h1 := e.thickenedTrace ax (pushout_sigmaCollar v)
  have e' : IsSurgeryTrace r l (sigmaMap g) (sigmaMap f) (HasCommonPreimage j i) u.reverse :=
    e.swap.congr fun x y => exists_congr fun _ => and_comm
  have h2 := (e'.thickenedTrace bx (pushout_sigmaCollar w)).swap
  rw [Trace.withCylinder, reverse_mul, Trace.reverse_reverse, reverse_cylinderTrace] at h2
  choose t et eg eh using fun s => (cv s).compare (cw s)
  exact h1.compare h2 ax.cover bx.cover (sigmaHomeomorph t)
    (fun x => congr_arg (Sigma.mk x.1) (et _ x.2))
    (fun y => congr_arg (Sigma.mk y.1) (eg _ y.2))
    (fun k => congr_arg (Sigma.mk k.1.1) (eh _ (k.1.2, k.2)))

end DifferentialTopology.Handles

end

end

end OAI
