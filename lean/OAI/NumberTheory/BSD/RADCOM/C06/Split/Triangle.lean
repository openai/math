module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Wt
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Defs
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.Cylinder
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.Restrict
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.Joint

/-!
# Triangles: transport and adding spectators
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Label
open Sheet

section

variable {G : Type*} [MeasurableSpace G] [Mul G] [MeasurableMul₂ G]
    {R S : Type*} [Ring R] [MetricSpace R] [RankedRing R]
    [Ring S] [MetricSpace S] [RankedRing S]
    {L M N : Label R G} {f : R →+* S}

theorem IsProd.post (h : IsProd L M N) (hf : Continuous f) :
    IsProd (L.post f) (M.post f) (N.post f) := by
  obtain ⟨J, rfl, rfl, rfl⟩ := h
  exact ⟨J.post f, J.fst_post hf, J.snd_post hf, (J.post_map hf measurable_mul).symm⟩

omit [MeasurableMul₂ G] in
theorem IsProd.map_eq (h : IsProd L M N) {J : Label R (G × G)}
    (hl : J.fst = L) (hr : J.snd = M) :
    J.map (fun x => x.1 * x.2) = N := by
  obtain ⟨K, rfl, rfl, rfl⟩ := h
  rw [ext_prod hl hr]

theorem IsProd.of_post [CompleteSpace R] [StandardBorelSpace G]
    (h : IsProd (L.post f) (M.post f) (N.post f))
    (hf : Continuous f) (hi : Function.Injective f) : IsProd L M N := by
  have hc : L.Commutes M := by
    intro s t
    refine Commute.of_map hi ?_
    rw [← event_post _ hf, ← event_post _ hf]
    exact h.commutes s t
  refine ⟨L.pair M, fst_pair hc, snd_pair hc, post_injective hf hi ?_⟩
  refine ((L.pair M).post_map hf measurable_mul).trans (h.map_eq ?_ ?_)
  · rw [fst_post _ hf, fst_pair hc]
  · rw [snd_post _ hf, snd_pair hc]

end

variable {C : Sheet} [C.Length] [C.Ranked] {G : Type*} [MeasurableSpace G]
    {X X' Y Y' Z Z' : C.Ob} {f g k : C.Arr}

theorem Stable.of_same {L : Label X.End G} {L' : Label X'.End G} {u : C.Cut}
    (h : L.Stable u) (e : L'.Same L) : L'.Stable u := by
  cases e.obj; rw [e.eq]; exact h

theorem Intertwines.of_same {L : Label X.End G} {M : Label Y.End G}
    {L' : Label X'.End G} {M' : Label Y'.End G} (h : L.Intertwines M f)
    (e : L'.Same L) (e' : M'.Same M) : L'.Intertwines M' f := by
  cases e.obj; cases e'.obj; rw [e.eq, e'.eq]; exact h

section

variable [Mul G] {L M N : Label X.End G} {L' M' N' : Label X'.End G}

theorem IsProd.of_same (h : IsProd L M N)
    (hl : L'.Same L) (hm : M'.Same M) (hn : N'.Same N) : IsProd L' M' N' := by
  cases hl.obj; rw [hl.eq, hm.eq, hn.eq]; exact h

theorem IsProd.stable (h : IsProd L M N) {u : C.Cut}
    (hl : L.Stable u) (hm : M.Stable u) : N.Stable u := by
  obtain ⟨J, rfl, rfl, rfl⟩ := h
  exact (stable_prod hl hm).map _

variable [MeasurableMul₂ G]

theorem IsProd.of_mono (h : IsProd L' M' N')
    (hl : L.Intertwines L' f) (hm : M.Intertwines M' f) (hn : N.Intertwines N' f)
    (mono : f.Mono) : IsProd L M N := by
  obtain ⟨J, rfl, rfl, rfl⟩ := h
  obtain ⟨K, hk⟩ := J.exists_pull hl.on mono (stable_prod hl.stable_im hm.stable_im)
  exact ⟨K, hk.fst.eq_src mono hl, hk.snd.eq_src mono hm,
    (hk.map measurable_mul).eq_src mono hn⟩

theorem IsProd.of_epi (h : IsProd L M N)
    (hl : L.Intertwines L' f) (hm : M.Intertwines M' f) (hn : N.Intertwines N' f)
    (epi : f.Epi) : IsProd L' M' N' := by
  obtain ⟨J, rfl, rfl, rfl⟩ := h
  obtain ⟨K, hk⟩ := J.exists_push hl.on epi (stable_prod hl.stable_ker hm.stable_ker)
  exact ⟨K, hk.fst.eq_tgt epi hl, hk.snd.eq_tgt epi hm,
    (hk.map measurable_mul).eq_tgt epi hn⟩

end

open Sheet.Arr Sheet.Ob

variable [C.Tensor]

section

variable [Nonempty G]

theorem Same.tensorRight {L : Label X.End G} {L' : Label X'.End G}
    (h : L.Same L') (Y : C.Ob) : (L.tensorRight Y).Same (L'.tensorRight Y) := by
  cases h.obj; rw [h.eq]

theorem Same.tensorLeft {L : Label X.End G} {L' : Label X'.End G}
    (h : L.Same L') (Y : C.Ob) : (L.tensorLeft Y).Same (L'.tensorLeft Y) := by
  cases h.obj; rw [h.eq]

variable (N : Label (X * Z).End G)

theorem into_insert_right (Y : C.Ob) :
    (N.tensorRight Y).Intertwines (N.insertFactor Y) (X.id * Z.swap Y) :=
  push_iso _ (by wt) (by wt)

theorem proj_insertFactor (Y : C.Ob) [C.Rectangle] [C.ProductLength] (s : Set G) :
    (N.insertFactor Y).proj s =
      X.id * Z.swap Y ⊚ (N.proj s * Y.id) ⊚ X.id * Y.swap Z := by
  rw [(N.into_insert_right Y).proj_eq (by wt), proj_tensorRight,
    Iso.inv_mul (by wt) (by wt)]
  have e : X.id.inv = X.id :=
    Iso.inv_eq_of_right (by wt) (by wt) (by rw [comp_id (by wt), tgt_id])
  rw [e, inv_swap]

variable [C.Rectangle] [C.ProductLength]

theorem cut_insertFactor (Y : C.Ob) (s : Set G) :
    (N.insertFactor Y).cut s = (X.id * Z.swap Y).map (N.cut s * Y.full) := by
  rw [← (N.into_insert_right Y).map_cut_epi (by wt), cut_tensorRight]

theorem into_insert_left (Y : C.Ob) :
    (N.tensorLeft Y).Intertwines (N.insertFactor Y) (Y.swap X * Z.id) := by
  have h := (N.swap_tensorLeft Y).andThen (N.into_insert_right Y)
  rwa [swap_mul_right, ← comp_assoc, ← id_mul_comp X (by wt),
    swap_swap, ← id_mul, id_comp (by wt)] at h

theorem law_insertFactor (Y : C.Ob) :
    (N.insertFactor Y).law = ENNReal.ofReal Y.rk • N.law :=
  ((N.into_insert_right Y).law_eq (by wt)).symm.trans (N.law_tensorRight Y)

/-- Move another spectator from left into middle. -/
theorem insert_more_left (P Y : C.Ob) :
    ((N.insertFactor Y).tensorLeft P).Intertwines (N.insertFactor (P * Y))
      (P.swap X * (Y * Z).id) := by
  apply ((N.into_insert_left Y).tensorLeft (show P.id :ₒ P ⟶ P from by wt)).cancel_epi
    (by wt) (by wt)
  have h := (N.into_insert_left (P * Y)).of_same (N.tensorLeft_mul P Y) (.refl _)
  rw [swap_mul_left, comp_mul_id (by wt)] at h
  simpa only [id_mul, mul_assoc (G := C.Arr)] using h

theorem insert_more_right (Y P : C.Ob) :
    ((N.insertFactor Y).tensorRight P).Intertwines (N.insertFactor (Y * P))
      ((X * Y).id * Z.swap P) := by
  apply ((N.into_insert_right Y).tensorRight (show P.id :ₒ P ⟶ P from by wt)).cancel_epi
    (by wt) (by wt)
  have h := (N.into_insert_right (Y * P)).of_same (N.tensorRight_mul Y P) (.refl _)
  rw [swap_mul_right, id_mul_comp X (by wt)] at h
  simpa only [id_mul, mul_assoc (G := C.Arr)] using h

omit [C.Tensor] [Nonempty G] [C.Rectangle] [C.ProductLength] in
theorem Intertwines.same_tgt {L : Label X.End G} {M : Label Y.End G} {N : Label Z.End G}
    (h : L.Intertwines M f) (e : f.Epi) (k : L.Intertwines N f) : M.Same N := by
  cases h.on.tgt.symm.trans k.on.tgt
  exact .of_eq (h.eq_tgt e k)

variable {N}

/-- Successive insertions just after X. -/
theorem insert_assoc {M : Label (X * Z').End G} (P Y : C.Ob)
    (hz : Z' = Y * Z) (h : M.Same (N.insertFactor Y)) :
    (M.insertFactor P).Same (N.insertFactor (P * Y)) := by
  subst Z'
  exact (M.into_insert_left P).same_tgt (by wt)
    ((N.insert_more_left P Y).of_same (h.tensorLeft P) (.refl _))

theorem Intertwines.insertFactor {N' : Label (X' * Z').End G}
    (h : N.Intertwines N' (f * k)) (hf : f :ₒ X ⟶ X') (hg : g :ₒ Y ⟶ Y') (hk : k :ₒ Z ⟶ Z') :
    (N.insertFactor Y).Intertwines (N'.insertFactor Y') (f * g * k) := by
  apply (N.into_insert_left Y).cancel_epi (by wt) (by wt)
  have e : f * g * k ⊚ Y.swap X * Z.id = Y'.swap X' * Z'.id ⊚ g * (f * k) := by
    rw [← mul_assoc g, ← comp_mul_comp (by wt) (by wt), ← comp_mul_comp (by wt) (by wt),
      swap_nat_on hg hf, comp_id hk.src, id_comp hk.tgt]
  rw [e]
  exact (h.tensorLeft hg).andThen (N'.into_insert_left Y')

section
variable [Mul G] [MeasurableMul₂ G] {L M N : Label X.End G}

theorem IsProd.tensorRight (h : IsProd L M N) (Y : C.Ob) :
    IsProd (L.tensorRight Y) (M.tensorRight Y) (N.tensorRight Y) := by
  simp only [tensorRight_eq_post]
  exact h.post (continuous_whiskerEndRight ..)

theorem IsProd.tensorLeft (h : IsProd L M N) (Y : C.Ob) :
    IsProd (L.tensorLeft Y) (M.tensorLeft Y) (N.tensorLeft Y) := by
  simp only [tensorLeft_eq_post]
  exact h.post (continuous_whiskerEndLeft ..)

end
end

variable [Group G] {L : Label (X * Y).End G} {M : Label (Y * Z).End G}
  {N : Label (X * Z).End G}
  {L' : Label (X' * Y').End G} {M' : Label (Y' * Z').End G}
  {N' : Label (X' * Z').End G}

theorem Triangle.of_same (h : Triangle L M N) (hx : X' = X) (hy : Y' = Y) (hz : Z' = Z)
    (hl : L'.Same L) (hm : M'.Same M) (hn : N'.Same N) : Triangle L' M' N' := by
  subst X' Y' Z'
  rwa [hl.eq, hm.eq, hn.eq]

theorem Triangle.isProd (h : Triangle L M N) :
    IsProd (L.tensorRight Z) ((M.tensorLeft X).rehost _) (N.insertFactor Y) := h

variable [C.Rectangle] [C.ProductLength] [MeasurableMul₂ G]

omit [MeasurableMul₂ G] in
private theorem via23 (hf : f :ₒ X ⟶ X') (hm : M.Intertwines M' (g * k)) :
    ((M.tensorLeft X).rehost (X * Y * Z)).Intertwines
      ((M'.tensorLeft X').rehost (X' * Y' * Z')) (f * g * k) := by
  rw [mul_assoc f]
  exact (hm.tensorLeft hf).of_same (rehost_same _ (mul_assoc ..).symm)
    (rehost_same _ (mul_assoc ..).symm)

theorem Triangle.of_mono (h : Triangle L' M' N') (hf : f :ₒ X ⟶ X') (hg : g :ₒ Y ⟶ Y') (hk : k :ₒ Z ⟶ Z')
    (hl : L.Intertwines L' (f * g)) (hm : M.Intertwines M' (g * k)) (hn : N.Intertwines N' (f * k))
    (mono : (f * g * k).Mono) : Triangle L M N :=
  h.isProd.of_mono (hl.tensorRight hk) (via23 hf hm) (hn.insertFactor hf hg hk) mono

theorem Triangle.of_epi (h : Triangle L M N) (hf : f :ₒ X ⟶ X') (hg : g :ₒ Y ⟶ Y') (hk : k :ₒ Z ⟶ Z')
    (hl : L.Intertwines L' (f * g)) (hm : M.Intertwines M' (g * k)) (hn : N.Intertwines N' (f * k))
    (epi : (f * g * k).Epi) : Triangle L' M' N' :=
  h.isProd.of_epi (hl.tensorRight hk) (via23 hf hm) (hn.insertFactor hf hg hk) epi

/-- Add a spectator on the left at vertex 2. -/
theorem Triangle.add₂ (h : Triangle L M N) (P : C.Ob) (he : Y' = P * Y)
    {L₂ : Label (X * Y').End G} {M₂ : Label (Y' * Z).End G}
    (hl : L₂.Same (L.insertFactor P)) (hm : M₂.Same (M.tensorLeft P)) :
    Triangle L₂ M₂ N := by
  subst Y'
  refine (h.isProd.tensorLeft P).of_epi ?_ ?_ (N.insert_more_left P Y) (by wt)
  · rw [id_mul, ← mul_assoc (swap P X)]
    exact ((L.into_insert_left P).tensorRight (show Z.id :ₒ Z ⟶ Z from by wt)).of_same
      (tensorLeft_tensorRight ..).symm (hl.tensorRight Z)
  · exact (M.intertwines_id.tensorLeft (swap_on P X)).of_same
      (((rehost_same _ (by wt)).tensorLeft P).trans (M.tensorLeft_mul P X))
      ((rehost_same _ (by wt)).trans ((hm.tensorLeft X).trans (M.tensorLeft_mul X P)))

/-- Add a spectator on the left at vertex 3. -/
theorem Triangle.add₃ (h : Triangle L M N) (P : C.Ob) (he : Z' = P * Z)
    {M₃ : Label (Y * Z').End G} {N₃ : Label (X * Z').End G}
    (hm : M₃.Same (M.insertFactor P)) (hn : N₃.Same (N.insertFactor P)) :
    Triangle L M₃ N₃ := by
  subst Z'
  refine (h.isProd.tensorRight P).of_epi ?_ ?_
    ((N.insert_more_right Y P).of_same (.refl _) (insert_assoc Y P rfl hn)) (by wt)
  · exact (L.intertwines_id.tensorRight (swap_on Z P)).of_same (L.tensorRight_mul Z P) (.refl _)
  · rw [id_mul, mul_assoc X.id]
    exact ((M.into_insert_right P).tensorLeft (show X.id :ₒ X ⟶ X from by wt)).of_same
      (((rehost_same _ (by wt)).tensorRight P).trans (tensorLeft_tensorRight ..))
      ((rehost_same _ (by wt)).trans (hm.tensorLeft X))

open OAI.NumberTheory.HeckeWeil.AR Cut

theorem Stable.of_left_cylinder {α : Type*} [MeasurableSpace α] [Nonempty α]
    {K : Label Y.End α} {v : C.Cut}
    (h : (K.tensorLeft X).Stable (X.full * v)) (hx : X.rk ≠ 0) (hv : v ≤ Y.full) : K.Stable v := by
  refine ⟨hv, fun s => gap_eq_zero.mp ?_⟩
  have e := gap_eq_zero.mpr (h.map_le s)
  rw [proj_tensorLeft, map_mul_cut (by simp) (by simpa), Ob.map_id, inf_idem,
    gap_mul_left le_rfl _ hv] at e
  · exact (mul_eq_zero.mp e).resolve_left hx
  · simpa using map_le_full (K.proj s) v

/-- Invariant cuts at vertices 2,3 induce a stable rectangle for the connecting edge. -/
theorem Triangle.stable_rect [MeasurableInv G] (h : Triangle L M N) (hx : X.rk ≠ 0)
    {u v : C.Cut} (hu : u ≤ Y.full) (hv : v ≤ Z.full)
    (hl : L.Stable (X.full * u)) (hn : N.Stable (X.full * v)) : M.Stable (u * v) := by
  apply Stable.of_left_cylinder _ hx (mul_le_full hu hv)
  rw [← mul_assoc X.full]
  refine Stable.of_same (h.isProd.inv_left.stable ((hl.tensorRight hv).map _) ?_)
    (rehost_same _ (by wt)).symm
  have e : (X.id * Z.swap Y).map (X.full * v * u) = X.full * u * v := by
    rw [mul_assoc X.full v, map_mul_cut (by simp)
      (by simpa using mul_le_full hv hu), Ob.map_id, inf_idem, map_swap_mul hv hu, mul_assoc X.full]
  exact e ▸ (N.into_insert_right Y).map_stable (hn.tensorRight hu)

end OAI.NumberTheory.BSD.RADCOM.Label
