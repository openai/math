module
public import OAI.NumberTheory.HeckeWeil.EN.GradeExact
public import OAI.NumberTheory.HeckeWeil.EN.ShortExact

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent.ENProof

open Filter AR

variable {s : Scale} {G : Geo s} {A B C D : Reg s}

section
variable {i : Value A B} {p : Value B C} {g : Gate (C ×ₑ A) B} (h : SectionCoords i p g)
include h

lemma lace_pure (x : Em G C) (y : Em G A) (u : G D) (f : Value D A) :
    Emit u (i ∘ₑ f) (g.act (x.val ⊗ₑ y.val)) ↔ Emit u f y.val := by
  have e : ((Gate.refl D).prod g).trans (Gate.shear (i ∘ₑ f)) =
      (Gate.shear (Value.inr C A ∘ₑ f)).trans ((Gate.refl D).prod g) := by
    apply Gate.ext
    rintro j ⟨d, c, a⟩
    simp [h.incl]
  have k : u ⊗ₑ g.act (x.val ⊗ₑ y.val) =
      ((Gate.refl D).prod g).act (u ⊗ₑ x.val ⊗ₑ y.val) := by simp
  rw [Emit, k, ← Gate.act_trans, e, Gate.act_trans, (Gate.act_injective _).eq_iff, ← Emit,
    tensor_in x.mem y.mem]
  exact and_iff_right (emit_zero ..)

lemma lace_decode (x : Em G C) (y : Em G A) :
    Emit (g.act (x.val ⊗ₑ y.val)) p x.val := by
  rw [emit_act_iff, show p ∘ₑ g.val = Value.fst _ _ by funext; exact h.quo ..]
  exact (member_self x.mem).fst _

lemma coords (j) (b : B j) :
    g j (p j b, (g.symm j b).2) = b := by
  obtain ⟨⟨c, a⟩, rfl⟩ := (g j).surjective b
  simp [h.quo]

lemma coords_add (j c d b) :
    g j (c, b) + g j (d, 0) = g j (c + d, b + carry g j (c, d)) := by
  have k := coords h j (g j (c, 0) + g j (d, 0))
  rw [h.add_p, h.quo, h.quo] at k
  rw [add_comm b, ← h.incl, show g j (c + d, carry g j (c, d)) = _ from k,
    add_right_comm, h.incl, zero_add]

variable {a : ℝ} {x : Em G C} {y : Em G A} (hx : Lower x.val a)
  (hc : CarryOK g a x y)
include hx hc

lemma lace_read {u : G D} (hu : Lower u a) {f : Value D C} (hf : Emit u f x.val) :
    Emit u (fun j d => g j (f j d, 0)) (g.act (x.val ⊗ₑ y.val)) := by
  have he := hc _ (hu.tensor hx) _ _ ((member_self x.mem).snd u) (hf.fst _)
  let k := Trip.act (G := G) g (x.val ⊗ₑ y.val)
  apply (k.symm.right u ≫ₑ Trip.assoc' ≫ₑ he.trip ≫ₑ hf.trip.left _ ≫ₑ
    Trip.assoc ≫ₑ k.right u).close (by simp)
  apply Gate.ext
  rintro j ⟨d, b⟩
  obtain ⟨⟨c, a⟩, rfl⟩ := (g j).surjective b
  simp [coords_add h]

lemma lace_test {u : G D} (hu : Lower u a) (f : Value D B) :
    Emit u f (g.act (x.val ⊗ₑ y.val)) ↔
      Emit u (p ∘ₑ f) x.val ∧ Emit u (Value.snd _ _ ∘ₑ g.symm.val ∘ₑ f) y.val := by
  let f' : Value D B := fun j d => g j (p j (f j d), 0)
  have e : i ∘ₑ Value.snd _ _ ∘ₑ g.symm.val ∘ₑ f = f - f' := by
    funext j d
    change i j _ = f j d - g j _
    rw [eq_sub_iff_add_eq, add_comm, h.incl, zero_add]
    exact coords h j _
  rw [← lace_pure h x, e]
  constructor
  · intro k
    have l := k.comp (lace_decode h x y) h.add_p
    exact ⟨l, k.sub (lace_read h hx hc hu l)⟩
  · rintro ⟨l, k⟩
    exact sub_add_cancel f f' ▸ k.add (lace_read h hx hc hu l)

end

variable [EA G] [EmAPI] [ProjLaw G]

lemma laced {A B C : Reg s} {i : Value A B} {p : Value B C}
    {g : Gate (C ×ₑ A) B} (h : SectionCoords i p g)
    {a b} (hab : a ≤ b) {x : Em G C} {y : Em G A}
    (hx : InCap a b x) (hy : InCap a b y)
    (hc : CarryOK g a x y) :
    Laced i p g a b x y := by
  rw [InCap, ← Em.lower_iff, ← Em.upper_iff] at hx hy
  have l := (hx.1.tensor hy.1).act g
  have u : Upper (g.act (x.val ⊗ₑ y.val)) b :=
    (lace_test h hx.1 hc (lower_anchor hab) _).mpr ⟨hx.2.emit _, hy.2.emit _⟩
  have v : (lace g x y).val = _ := Em.val_ofState (subset_closure (by
    refine ⟨(lace_test h hx.1 hc l _).mpr ⟨lace_decode h x y, ?_⟩, _, _, l, u⟩
    rw [emit_act_iff, Value.comp_id, Value.comp_assoc,
      show g.symm.val ∘ₑ g.val = Value.id _ by funext; simp, Value.comp_id]
    exact (member_self y.mem).snd _))
  have r : restrict i (lace g x y) = y := by
    refine eq_of_forall_ge_iff (fun z => ?_)
    rw [restrict_iff h.shortExact.monoMap, v, ← Em.emit_iff]
    exact lace_pure h x y _ (Value.id _)
  refine ⟨?_, v, ?_, r, fun u hu f => by rw [v, lace_test h hx.1 hc hu]⟩
  · rw [InCap, ← Em.lower_iff, ← Em.upper_iff, v]
    exact ⟨l, u⟩
  · symm
    refine eq_of_len ((project_iff h.shortExact.onto ..).mpr (by
      rw [v]; exact lace_decode h x y)) ?_
    have k := graded_len h.shortExact (lace g x y)
    rw [r, ← Em.len_val (lace ..), v, Gate.len_act, len_tensor, Em.len_val, Em.len_val] at k
    exact (add_right_cancel k).le

lemma val_inflate {A B C : Reg s} {i : Value A B} {p : Value B C}
    {g : Gate (C ×ₑ A) B} (h : SectionCoords i p g)
    {a} {x : Em G C} (hx : anchor a ≤ x) :
    (pull a p x).val = g.act (x.val ⊗ₑ anchor a) := by
  have k : IsClosed {y : Em G C | (pull a p y).val = g.act (y.val ⊗ₑ anchor a)} :=
    isClosed_eq (Em.isometry_val.continuous.comp (continuous_pull h.shortExact.onto.quasi _))
      (g.continuous_act.comp (continuous_tensor.comp
        (Em.isometry_val.continuous.prodMk continuous_const)))
  apply k.mem_of_tendsto (tendsto_cap x)
  filter_upwards [eventually_ge_atTop a] with b hb
  let y := x ⊓ anchor b
  have hy : InCap a b y := ⟨le_inf hx (anchor_mono hb), inf_le_right⟩
  have l := laced h hb hy ⟨le_rfl, anchor_mono hb⟩
    (fun _ u hu _ _ _ _ => by rw [Em.val_anchor]; exact hu.emit_anchor _)
  have e := (descend h.shortExact l.cap.1).mpr l.rest.le
  rw [l.proj] at e
  change (pull _ _ y).val = g.act (y.val ⊗ₑ anchor a)
  rw [e, l.val, Em.val_anchor]

lemma project_fst {A B : Reg s} (x : Em G (A ×ₑ B)) :
    project (Value.fst _ _) x = x.port := by
  refine eq_of_forall_le_iff (fun y => ?_)
  rw [project_iff Onto.fst, le_port]

lemma restrict_inr {A B : Reg s} (x : Em G (A ×ₑ B)) :
    restrict (Value.inr _ _) x = x.ker := by
  refine eq_of_forall_ge_iff (fun y => ?_)
  rw [restrict_iff MonoMap.inr, ker_le]

lemma precision_descend {A B C : Reg s} {p : Value B C}
    (hp : ∀ j x y, p j (x + y) = p j x + p j y)
    (hs : ∀ j, Function.Surjective (p j))
    {f : Value A B} (hf : Quasi f)
    (hr : ∀ j b, p j b = 0 → ∃ a, f j a = b)
    {a} {x : Em G B} (hx : anchor a ≤ x)
    (hk : pull a f x = anchor a) :
    pull a p (project p x) = x := by
  let q (j) : B j →+ C j := AddMonoidHom.mk' (p j) (hp j)
  let K : Reg s := {
    carrier j := (q j).ker
    bd := by
      obtain ⟨M, h⟩ := B.bd
      exact ⟨M, h.mono fun _ b => (Scale.cost_mono (Nat.card_le_card_of_injective _
        Subtype.val_injective)).trans b⟩ }
  let i : Value K B := fun _ => Subtype.val
  have he : ShortExact i p := ShortExact.of (by intros; rfl) hp
    (fun _ => Subtype.val_injective) hs
    (fun _ _ => ⟨fun h => ⟨⟨_, h⟩, rfl⟩, by rintro ⟨b, rfl⟩; exact b.2⟩)
  choose r k using fun j (b : K j) => hr j _ b.2
  rw [descend he hx, restrict_iff he.monoMap, ← show f ∘ₑ r = i by funext; exact k ..,
    ← emit_pull hf ((Em.lower_iff ..).mpr le_rfl), hk, Em.val_anchor, Em.val_anchor]
  exact (lower_anchor_self _).emit_anchor _

end OAI.NumberTheory.HeckeWeil.Ent.ENProof
