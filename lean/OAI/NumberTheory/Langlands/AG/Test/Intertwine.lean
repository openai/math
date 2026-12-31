module

public import OAI.NumberTheory.Langlands.AG.Units

/-!
# Transport of actions
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

variable {C : Type 1} [Category.{1} C] [BM C] {X Y : C} {f : Y ⟶ X}

namespace Test

attribute [local instance] good

lemma goodU (s : Test f) (h : BRep f) : Good s.U := h s.pb

abbrev Action (s : Test f) := CH s.T →ₗ[ℚ] CH s.U

/-- Action maps intertwined by push; use for proper arrows. -/
structure Inter {s t : Test f} (a : s.T ⟶ t.T) (m : s.Action) (n : t.Action) : Prop where
  proper : BProper a
  w : a ≫ t.u = s.u
  comm : ∃ b : s.U ⟶ t.U, b ≫ t.v = s.v ∧ b ≫ t.p = s.p ≫ a ∧
    ∀ x, n (push a x) = push b (m x)

namespace Inter

variable {s t u : Test f} {m : s.Action} {n : t.Action} {o : u.Action}
  {a : s.T ⟶ t.T} {b : s.U ⟶ t.U} {c : t.T ⟶ u.T}

lemma eq (h : Inter a m n) (ev : b ≫ t.v = s.v) (ep : b ≫ t.p = s.p ≫ a)
    (x) : n (push a x) = push b (m x) := by
  obtain ⟨d,hv,hp,e⟩ := h.comm
  obtain rfl : b = d := t.pb.hom_ext (ev.trans hv.symm) (ep.trans hp.symm)
  exact e x

variable [BMLaws C] (hf : BRep f)

include hf

lemma id (m : s.Action) : Inter (𝟙 _) m m :=
  letI := s.goodU hf
  ⟨.id _, Category.id_comp _, 𝟙 _, Category.id_comp _, by simp, by simp only [push_id, implies_true]⟩

lemma comp (h : Inter a m n) (k : Inter c n o) : Inter (a ≫ c) m o := by
  obtain ⟨b,tb,bv⟩ := map_pb s.pb t.pb h.w
  obtain ⟨d,td,dv⟩ := map_pb t.pb u.pb k.w
  refine ⟨h.proper.comp k.proper, by rw [Category.assoc, k.w, h.w], b ≫ d,
    by rw [Category.assoc,dv,bv], (tb.paste_horiz td).w, fun x => ?_⟩
  have := s.goodU hf
  have := t.goodU hf
  have := u.goodU hf
  rw [push_comp h.proper k.proper, k.eq dv td.w, h.eq bv tb.w,
    push_comp (h.proper.base tb.flip) (k.proper.base td.flip)]

lemma cancelLeft (ha : BEquiv a) (hc : BProper c) (wc : c ≫ u.u = t.u)
    (h : Inter a m n) (k : Inter (a ≫ c) m o) :
    Inter c n o := by
  obtain ⟨b,tb,bv⟩ := map_pb s.pb t.pb h.w
  obtain ⟨d,td,dv⟩ := map_pb t.pb u.pb wc
  refine ⟨hc,wc,d,dv,td.w,fun x => ?_⟩
  obtain ⟨x,rfl⟩ := (ha.bijective (.id_horiz a)).2 x
  have := s.goodU hf
  have := t.goodU hf
  have := u.goodU hf
  rw [← push_comp h.proper hc, h.eq bv tb.w,
    ← push_comp (h.proper.base tb.flip) (hc.base td.flip)]
  exact k.eq (by rw [Category.assoc,dv,bv]) (tb.paste_horiz td).w x

lemma cancelRight (ha : BProper a) (wa : a ≫ t.u = s.u) (hc : BEquiv c)
    (h : Inter c n o) (k : Inter (a ≫ c) m o) :
    Inter a m n := by
  obtain ⟨b,tb,bv⟩ := map_pb s.pb t.pb wa
  obtain ⟨d,td,dv⟩ := map_pb t.pb u.pb h.w
  refine ⟨ha,wa,b,bv,tb.w,fun x => ?_⟩
  have := s.goodU hf
  have := t.goodU hf
  have := u.goodU hf
  apply (hc.bijective td.flip).1
  rw [← h.eq dv td.w, ← push_comp ha h.proper,
    ← push_comp (ha.base tb.flip) (h.proper.base td.flip)]
  exact k.eq (by rw [Category.assoc,dv,bv]) (tb.paste_horiz td).w x

omit hf [BMLaws C] in
lemma exists_push (ha : BEquiv a) (wa : a ≫ t.u = s.u) (m : s.Action) :
    ∃ n : t.Action, Inter a m n := by
  obtain ⟨b,tb,bv⟩ := map_pb s.pb t.pb wa
  let e := LinearEquiv.ofBijective _ (ha.bijective (.id_horiz a))
  refine ⟨push b ∘ₗ m ∘ₗ e.symm, ha.proper, wa, b, bv, tb.w, fun x => ?_⟩
  change push b (m (e.symm (e x))) = _
  rw [LinearEquiv.symm_apply_apply]

omit [BMLaws C] in
lemma exists_pull (ha : BEquiv a) (wa : a ≫ t.u = s.u) (n : t.Action) :
    ∃ m : s.Action, Inter a m n := by
  have := t.goodU hf
  obtain ⟨b,tb,bv⟩ := map_pb s.pb t.pb wa
  let e := LinearEquiv.ofBijective _ (ha.bijective tb.flip)
  exact ⟨e.symm.toLinearMap ∘ₗ n ∘ₗ push a, ha.proper, wa, b, bv, tb.w,
    fun _ => (e.apply_symm_apply _).symm⟩

end Inter
end Test
end OAI.NumberTheory.Langlands.AG
