module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Build.Template
public import OAI.NumberTheory.Langlands.Port.TensorEnd
import OAI.NumberTheory.Langlands.Ctx.PositionLaws

/-! # Permuting placements in the second index -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Build

open scoped Ac in
theorem insertIso_mk {C : Ac} [Tensor C] {X Y : C} (P : C)
    (e : IsoA (X ⊗ₒ P) Y) (f : IsoA X X) :
    (Port.mk P e).insertIso f = e.symm.trans ((f.tensor (.refl P)).trans e) :=
  IsoA.ext (Port.insert_mk P e f.hom)

open Filter

variable {R : Arith} {W : Wires R} {I : Type} {U : UFrame I} {a : Mat}

namespace Spot

abbrev Auto (s : Spot) := Ctx.Iso s.w.toCtx s.w.toCtx

theorem permute_aux (g : Sym) (s : Spot) (p : Set s.w.pos) (hp : p.Finite) :
    ∃ f : Auto s, ∀ i ∈ p,
      g • s.e.wire i ∈ s.e.range → s.e.wire (f i) = g • s.e.wire i := by
  classical
  induction p, hp using Set.Finite.induction_on with
  | empty => exact ⟨.refl _, by simp⟩
  | @insert i p hi _ ih =>
    obtain ⟨f,hf⟩ := ih
    by_cases h : g • s.e.wire i ∈ s.e.range
    · obtain ⟨j,hj⟩ := h
      have lab : s.w.lab (f i) = s.w.lab j := by
        rw [f.lab, ← s.e.tag j, hj, ← s.e.tag i]; rfl
      let sw : Auto s := ⟨Equiv.swap (f i) j, fun k => by
        by_cases h : k = f i
        · subst k; rw [Equiv.swap_apply_left, lab]
        by_cases h' : k = j
        · subst k; rw [Equiv.swap_apply_right, lab]
        rw [Equiv.swap_apply_of_ne_of_ne h h']⟩
      refine ⟨f.trans sw, ?_⟩
      intro k hk hk'
      change s.e.wire (Equiv.swap (f i) j (f k)) = _
      rcases hk with rfl|hk
      · rw [Equiv.swap_apply_left, hj]
      · have hk₁ : k ≠ i := by rintro rfl; contradiction
        have hk₂ : f k ≠ j := fun he => hk₁ <|
          s.e.injective (MulAction.injective g (by dsimp; rw [← hf k hk hk', he, hj]))
        rw [Equiv.swap_apply_of_ne_of_ne (f.equiv.injective.ne hk₁) hk₂, hf k hk hk']
    · exact ⟨f, by
        rintro k (rfl|hk) hk'
        · contradiction
        · exact hf k hk hk'⟩

def permute (g : Sym) (s : Spot) := (permute_aux g s _ Set.finite_univ).choose

theorem permutes (g : Sym) (s : Spot) (i)
    (h : g • s.e.wire i ∈ s.e.range) :
    s.e.wire (permute g s i) = g • s.e.wire i :=
  (permute_aux g s _ Set.finite_univ).choose_spec i trivial h

def lift (W : Wires R) (g : Sym) (s : Spot) :
    IsoA (W.obj s.w).inB (W.obj s.w).inB :=
  (permute g s).coh W.label

variable {s t : Spot}

theorem wire_into (h : s ≤ t) (i) : t.e.wire (into h i) = s.e.wire i :=
  congrArg (·.wire i) (pull_into h)

theorem rename_into (g : Sym) (h : s ≤ t) (k : s.rename g ≤ t) :
    (into h).trans (permute g t).emb = into k := by
  apply Ctx.Emb.ext
  intro i
  apply t.e.injective
  change t.e.wire (permute g t (into h i)) = _
  rw [permutes]
  · rw [wire_into, wire_into]; rfl
  · rw [wire_into]; exact k ⟨i,rfl⟩

theorem lift_line (W : Wires R) (g : Sym) (h : s ≤ t) (k : s.rename g ≤ t) :
    (line W h).trans (.ofIso (lift W g t)) = line W k := by
  symm
  change (into k).port W.label = _
  rw [← rename_into g h k, Ctx.Emb.port_trans, Ctx.Iso.port_emb]
  rfl

/-- In a finitary case the permutation is exactly insert. -/
private theorem finitary (g : Sym) (f : Auto s) (h : s ≤ t)
    (hg : g • s.e = s.e.pull f.emb) (hs : ∀ w ∉ s.e.range, g • w = w)
    (d : (into h).Split) :
    permute g t = d.iso.symm.trans ((f.pair (.refl d.rest)).trans d.iso) := by
  have arg (i j) (he : g • t.e.wire i = t.e.wire j) : permute g t i = j :=
    t.e.injective ((permutes g t i (he ▸ t.e.wire_mem j)).trans he)
  apply Ctx.Iso.ext
  intro i
  obtain ⟨i,rfl⟩ := d.iso.equiv.surjective i
  change _ = d.iso ((f.pair (.refl d.rest)) (d.iso.equiv.symm (d.iso i)))
  rw [Equiv.symm_apply_apply]
  apply arg
  rcases i with i|j
  · change _ = t.e.wire (d.iso (.inl (f i)))
    rw [d.spec, d.spec, wire_into, wire_into]
    exact congrArg (·.wire i) hg
  · apply hs
    rintro ⟨i,hi⟩
    rw [← wire_into h i, ← d.spec] at hi
    exact Sum.inl_ne_inr (d.iso.equiv.injective (t.e.injective hi))

theorem lift_finite (W : Wires R) (g : Sym) (f : Auto s) (h : s ≤ t)
    (hg : g • s.e = s.e.pull f.emb) (hs : ∀ w ∉ s.e.range, g • w = w) :
    lift W g t = (line W h).insertIso (f.coh W.label) := by
  let d := (into h).split
  change (permute g t).coh W.label = ((into h).port W.label).insertIso (f.coh W.label)
  rw [finitary g f h hg hs d, Ctx.Iso.coh_trans, Ctx.Iso.coh_trans, Ctx.Iso.coh_symm,
    Ctx.Iso.coh_pair, Ctx.Iso.coh_refl, Ctx.Emb.port_split _ d]
  exact (insertIso_mk (d.rest.eval W.label) (d.iso.coh W.label) (f.coh W.label)).symm

end Spot

private theorem Chip.rename_send (c : Chip W a) (g : Sym) (s : Spot)
    (h : c.spot ≤ s) (k : (c.rename g).spot ≤ s) :
    (Port.ofIso (Spot.lift W g s)).arrayPP (c.send h) = (c.rename g).send k := by
  rw [send, ← Port.arrayPP_trans, Spot.lift_line W g h k]
  rfl

theorem Bears.rename {c : I → Chip W a} {y : (k : Idx I) → (obj W k).arrayPP.pred a}
    (h : Bears U c y) (g : Sym) :
    Bears U (fun i => (c i).rename g)
      (fun k => (Port.ofIso (Spot.lift W g k.2)).arrayPP (y k)) := by
  filter_upwards [h, eventual U (fun i => ((c i).rename g).spot)] with k h k'
  obtain ⟨h,he⟩ := h
  exact ⟨k', he.symm ▸ (c _).rename_send g _ h k'⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Build
