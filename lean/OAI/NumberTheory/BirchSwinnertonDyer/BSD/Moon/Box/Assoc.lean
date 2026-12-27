module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.TensorCompare

/-!
# Associativity of derived tensor

We pass through an action qMap on raw tensors when targets are
divisible. This lets us use the raw associator on inflated representatives
directly and see that it is natural in derived arrows. We track the
compatibility with comparison maps from raw tensors, even without
hypotheses on the three inputs; so coherence identities can be checked
on raw tensors.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open CategoryTheory Plate

variable {X Y : Land} {p : Nat.Primes}
variable {A A' A'' B B' B'' C C' : Box X}

namespace boxdot

/-- Action varying both arguments, right first. -/
@[expose] def qMap (p : Nat.Primes) (s : A ⟶ A') (t : B ⟶ B') :
    boxdot p A B ⟶ boxdot p A' B' :=
  qL p A t ≫ qR p B' s

theorem deg_qMap {s : A ⟶ A'} {t : B ⟶ B'} (ds : Deg 0 s) (dt : Deg 0 t) :
    Deg 0 (qMap p s t) :=
  (deg_qL dt).compR (deg_qR ds)

theorem qMap_dcl (a' : A'.IsDivisible) (b' : B'.IsDivisible)
    {u : A.raw A'} {v : B.raw B'}
    (hu : (A.raw A').Cycle u) (hv : (B.raw B').Cycle v) :
    qMap p (dcl u) (dcl v) = dcl (map p u v) := by
  rw [qMap,qL_dcl b' hv,qR_dcl a' hu,map,
    dcl_comp ((whiskerRight ..).cycle hu) ((whiskerLeft ..).cycle hv)]

variable (p) in
theorem isIso_qMap (a : A.IsDivisible) (b : B.IsDivisible)
    (a' : A'.IsDivisible) (b' : B'.IsDivisible)
    (s : A ⟶ A') (t : B ⟶ B') [IsIso s] [IsIso t] :
    IsIso (qMap p s t) := by
  have := isIso_qR p B' a a' s
  have := isIso_qL p A b b' t
  unfold qMap
  infer_instance

theorem pb_qMap (f : Y ⟶ X) (a' : A'.IsDivisible) (b' : B'.IsDivisible)
    (s : A ⟶ A') (t : B ⟶ B') :
    pb f (qMap p s t) = qMap p (pb f s) (pb f t) := by
  rw [qMap, qMap, pb_comp,pb_qL _ b',pb_qR _ a']

@[reassoc] theorem comp_qMap
    (a' : A'.IsDivisible) (b' : B'.IsDivisible)
    (a'' : A''.IsDivisible) (b'' : B''.IsDivisible)
    {s : A ⟶ A'} (t : B ⟶ B') (s' : A' ⟶ A'') {t' : B' ⟶ B''}
    (h : Deg 0 s ∨ Deg 0 t') :
    qMap p s t ≫ qMap p s' t' = qMap p (s ≫ s') (t ≫ t') := by
  unfold qMap
  rw [Category.assoc,qR_comp a' a'',qL_comp b' b'',Category.assoc]
  rcases h with h|h
  · rw [q_exchange_s_assoc a' b'' h]
  · rw [q_exchange_t_assoc a' b'' _ h]

theorem assoc_map (u : A.raw A') (v : B.raw B') (w : C.raw C') :
    (assoc p A' B' C').comp (map p (map p u v) w) =
      (map p u (map p v w)).comp (assoc p A B C) := by
  unfold map
  rw [whiskerRight_comp, whiskerLeft_comp, raw.comp_assoc, ← raw.comp_assoc,
    assoc_natural_left, raw.comp_assoc,
    ← raw.comp_assoc (assoc ..), assoc_natural_middle, raw.comp_assoc,
    assoc_natural_right]
  simp only [raw.comp_assoc]

theorem cycle_map {u : A.raw A'} {v : B.raw B'}
    (hu : (A.raw A').Cycle u) (hv : (B.raw B').Cycle v) :
    ((boxdot p A B).raw (boxdot p A' B')).Cycle (map p u v) :=
  raw.cycle_comp ((whiskerRight ..).cycle hu) ((whiskerLeft ..).cycle hv)

private theorem aq_raw (a : A'.IsDivisible) (b : B'.IsDivisible) (c : C'.IsDivisible)
    {u : A.raw A'} {v : B.raw B'} {w : C.raw C'}
    (hu : (A.raw A').Cycle u) (hv : (B.raw B').Cycle v) (hw : (C.raw C').Cycle w) :
    qMap p (qMap p (dcl u) (dcl v)) (dcl w) ≫ dcl (assoc p A' B' C') =
      dcl (assoc p A B C) ≫ qMap p (dcl u) (qMap p (dcl v) (dcl w)) := by
  rw [qMap_dcl a b hu hv,qMap_dcl b c hv hw,
    qMap_dcl (a.boxdot p b) c (cycle_map hu hv) hw,
    qMap_dcl a (b.boxdot p c) hu (cycle_map hv hw),
    ← dcl_comp closed_assoc.cyc (cycle_map (cycle_map hu hv) hw),
    ← dcl_comp (cycle_map hu (cycle_map hv hw)) closed_assoc.cyc,assoc_map]

@[reassoc] theorem assoc_q
    (a : A'.IsDivisible) (b : B'.IsDivisible) (c : C'.IsDivisible)
    (s : A ⟶ A') (t : B ⟶ B') (u : C ⟶ C') :
    qMap p (qMap p s t) u ≫ dcl (assoc p A' B' C') =
      dcl (assoc p A B C) ≫ qMap p s (qMap p t u) := by
  obtain ⟨_,hs,es⟩ := exists_rep s
  obtain ⟨_,ht,et⟩ := exists_rep t
  obtain ⟨_,hu,eu⟩ := exists_rep u
  have d := A'.divisible_resolve
  have e := B'.divisible_resolve
  have f := C'.divisible_resolve
  have := isIso_qMap p b c e f (dcl B'.embed) (dcl C'.embed)
  have := isIso_qMap p a (b.boxdot p c) d (e.boxdot p f)
    (dcl A'.embed) (qMap p (dcl B'.embed) (dcl C'.embed))
  rw [← cancel_mono (qMap p (dcl A'.embed) (qMap p (dcl B'.embed) (dcl C'.embed))),
    Category.assoc, Category.assoc,
    ← aq_raw d e f A'.closed_embed.cyc B'.closed_embed.cyc C'.closed_embed.cyc,
    comp_qMap_assoc (a.boxdot p b) c (d.boxdot p e) f _ _ (.inr (deg_dcl_embed _)),
    comp_qMap a b d e _ _ (.inr (deg_dcl_embed _)),
    comp_qMap a (b.boxdot p c) d (e.boxdot p f) _ _
      (.inr (deg_qMap (deg_dcl_embed _) (deg_dcl_embed _))),
    comp_qMap b c e f _ _ (.inr (deg_dcl_embed _)), ← es, ← et, ← eu]
  exact aq_raw d e f hs ht hu

end boxdot

open boxdot (qMap)

variable (p A B C) in
/-- Associator for the derived tensor. -/
def associator : (A ⊙[p] B) ⊙[p] C ⟶ A ⊙[p] B ⊙[p] C :=
  qMap p (inv (dcl (A ⊙[p] B).infIn)) (𝟙 C.inflate) ≫
    dcl (boxdot.assoc p A.inflate B.inflate C.inflate) ≫
    qMap p (𝟙 A.inflate) (dcl (B ⊙[p] C).infIn)

@[simp] theorem deg_associator : Deg 0 (associator p A B C) :=
  (boxdot.deg_qMap (deg_infIn _).inv₀ (deg_id _)).compR
    (boxdot.closed_assoc.deg_dcl.compR (boxdot.deg_qMap (deg_id _) (deg_infIn _)))

instance : IsIso (dcl (boxdot.assoc p A B C)) :=
  (boxdot.closed_assoc.qi_of_bij boxdot.bij_assoc).iso

instance : IsIso (associator p A B C) := by
  have := boxdot.isIso_qMap p (divisible_inflate _) C.divisible_inflate
    (divisible_tensor p A B) C.divisible_inflate (inv (dcl (A ⊙[p] B).infIn)) (𝟙 _)
  have := boxdot.isIso_qMap p A.divisible_inflate (divisible_tensor p B C)
    A.divisible_inflate (divisible_inflate _) (𝟙 _) (dcl (B ⊙[p] C).infIn)
  unfold associator
  infer_instance

theorem tensorHom_qMap (s : A ⟶ A') (t : B ⟶ B') :
    tensorHom p s t = qMap p (infMap s) (infMap t) := by
  erw [tensorHom,tensorL,tensorR]
  rfl

@[simp] theorem pb_associator (f : Y ⟶ X) :
    pb f (associator p A B C) =
      associator p (pull f A) (pull f B) (pull f C) := by
  unfold associator
  erw [pb_comp]
  rw [pb_comp]
  erw [boxdot.pb_qMap _ (divisible_tensor _ _ _) (divisible_inflate _),
    pb_dcl _ boxdot.closed_assoc.cyc,
    boxdot.pb_qMap _ (divisible_inflate _) (divisible_inflate _),
    boxdot.rp_assoc,pb_infIn (B ⊙[p] C)]
  simp
  rfl

@[reassoc] theorem associator_natural (s : A ⟶ A') (t : B ⟶ B') (u : C ⟶ C') :
    tensorHom p (tensorHom p s t) u ≫ associator p A' B' C' =
      associator p A B C ≫ tensorHom p s (tensorHom p t u) := by
  have lh : infMap (tensorHom p s t) ≫ inv (dcl (A' ⊙[p] B').infIn) =
      inv (dcl (A ⊙[p] B).infIn) ≫ qMap p (infMap s) (infMap t) := by
    erw [infMap_apply, ← tensorHom_qMap]
    simp
  have rh := infIn_infMap (tensorHom p t u)
  unfold associator
  erw [tensorHom_qMap (tensorHom p s t),tensorHom_qMap s (tensorHom p t u),
    boxdot.comp_qMap_assoc (divisible_inflate _) (divisible_inflate _)
      (divisible_tensor p A' B') C'.divisible_inflate _ _ (.inr (deg_id _))]
  rw [Category.assoc, Category.assoc]
  erw [boxdot.comp_qMap A.divisible_inflate (divisible_inflate _)
      (divisible_inflate _) (divisible_inflate _) _ _ (.inl (deg_id _)),
    Category.id_comp,Category.comp_id,lh,rh]
  erw [← Category.id_comp (infMap u),
    ← boxdot.comp_qMap_assoc (divisible_tensor p A B) C.divisible_inflate
      (divisible_tensor p A' B') C'.divisible_inflate _ _
      (.inl (deg_infIn (A ⊙[p] B)).inv₀),
    boxdot.assoc_q_assoc A'.divisible_inflate B'.divisible_inflate C'.divisible_inflate,
    boxdot.comp_qMap A'.divisible_inflate (divisible_tensor p B' C')
      A'.divisible_inflate (divisible_inflate _) _ _ (.inr (deg_infIn _)),
    Category.comp_id,tensorHom_qMap]

@[reassoc] theorem associator_natural_left (s : A ⟶ A') :
    s ▷[p] B ▷[p] C ≫ associator p A' B C =
      associator p A B C ≫ s ▷[p] B ⊙[p] C := by
  simpa using associator_natural (p := p) s (𝟙 B) (𝟙 C)

@[reassoc] theorem associator_natural_middle (t : B ⟶ B') :
    (A ◁[p] t) ▷[p] C ≫ associator p A B' C =
      associator p A B C ≫ A ◁[p] t ▷[p] C := by
  simpa using associator_natural (p := p) (𝟙 A) t (𝟙 C)

@[reassoc] theorem associator_natural_right (u : C ⟶ C') :
    A ⊙[p] B ◁[p] u ≫ associator p A B C' =
      associator p A B C ≫ A ◁[p] B ◁[p] u := by
  simpa using associator_natural (p := p) (𝟙 A) (𝟙 B) u

theorem fromRaw_qMap :
    fromRaw p A B = qMap p (dcl A.infIn) (dcl B.infIn) :=
  fromRaw_q ..

@[reassoc] theorem fromRaw_tensor_qMap (s : A ⟶ A') (t : B ⟶ B') :
    fromRaw p A B ≫ tensorHom p s t =
      qMap p (s ≫ dcl A'.infIn) (t ≫ dcl B'.infIn) := by
  erw [fromRaw_qMap,tensorHom_qMap,
    boxdot.comp_qMap A.divisible_inflate B.divisible_inflate
      A'.divisible_inflate B'.divisible_inflate _ _ (.inl (deg_infIn _)),
    infIn_infMap,infIn_infMap]

@[reassoc] theorem fromRaw_associator :
    fromRaw p (boxdot p A B) C ≫
        fromRaw p A B ▷[p] C ≫ associator p A B C =
      dcl (boxdot.assoc p A B C) ≫
        fromRaw p A (boxdot p B C) ≫
        A ◁[p] fromRaw p B C := by
  rw [← tensorHom_id, ← id_tensorHom (fromRaw p B C),
    fromRaw_tensor_qMap_assoc,fromRaw_tensor_qMap,Category.id_comp,Category.id_comp]
  unfold associator
  erw [boxdot.comp_qMap_assoc (divisible_inflate _) C.divisible_inflate
      (divisible_tensor p A B) C.divisible_inflate _ _ (.inr (deg_id _)),
    Category.comp_id]
  rw [Category.assoc (fromRaw p A B), IsIso.hom_inv_id, Category.comp_id]
  erw [fromRaw_qMap, boxdot.assoc_q_assoc A.divisible_inflate B.divisible_inflate C.divisible_inflate,
    boxdot.comp_qMap A.divisible_inflate (divisible_tensor p B C)
      A.divisible_inflate (divisible_inflate _) _ _ (.inr (deg_infIn _)),
    Category.comp_id,fromRaw_qMap]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
