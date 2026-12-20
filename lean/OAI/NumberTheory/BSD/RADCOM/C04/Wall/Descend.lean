module
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.MarkBasic

/-!
# Transport of laws along epis and monos
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.WallRep
open Sheet Sheet.Arr Sheet.Ob

variable {J : Type} {C : Sheet}
  {W W' W'' : WallRep C J} {D D' : WallDom}
  {A B : HMat ℕ} {p q : Wall J} {f g : HMat ℕ → C.Arr}
  {T : Tower} {P P' : HMat ℕ → Prop} {m m' m'' : MarkMap T C}

private theorem paste {a b c x y u v : C.Arr}
    (h : b ⊚ x = u ⊚ a) (k : c ⊚ y = v ⊚ b) :
    c ⊚ (y ⊚ x) = (v ⊚ u) ⊚ a := by
  rw [← comp_assoc, k, comp_assoc, h, comp_assoc]

/-- Prove laws by testing equality against maps to/from other systems.
For example, one epi into `W` or mono out of `W` suffices. -/
theorem laws_test (dc : D.Closed) (t : W.Typed D)
    (sep : ∀ ⦃A B a b⦄, D.Valid A → D.Valid B →
      (a :ₒ W.X A ⟶ W.X B) → (b :ₒ W.X A ⟶ W.X B) →
      (∀ ⦃V : WallRep C J⦄ ⦃f⦄, V.Laws D → V.Hom D W f → a ⊚ f A = b ⊚ f A) →
      (∀ ⦃V : WallRep C J⦄ ⦃f⦄, V.Laws D → W.Hom D V f → f B ⊚ a = f B ⊚ b) →
      a = b) :
    W.Laws D where
  on := t.on
  zero {A p} hA hp e := by
    have e' : A + p.wt = A := by rw [p.wt_zero e, add_zero]
    apply sep hA hA _ (by wt)
    · intro V f l h
      rw [← h.comm hA hp, l.zero hA hp e, e', comp_id (h.on hA).src, id_comp (h.on hA).tgt]
    · intro V f l h
      have := h.comm hA hp
      rw [l.zero hA hp e, e', id_comp (h.on hA).tgt] at this
      rw [this, comp_id (h.on hA).src]
    · simpa only [e'] using t.on hA hp
  add {A p q} hA hp hq ha := by
    have s := dc.step_add hp hq
    have b := dc.step hA hp
    have e : A + (p + q).wt = A + p.wt + q.wt := by rw [ha.wt_add, add_assoc]
    refine sep hA (dc.step b hq) (by rw [← e]; exact t.on hA s)
      ((t.on b hq).comp (t.on hA hp)) ?_ ?_
    · intro V f l h
      rw [← h.comm hA s, e, l.add hA hp hq ha]
      exact paste (h.comm hA hp) (h.comm b hq)
    · intro V f l h
      rw [paste (h.comm hA hp) (h.comm b hq), ← e, h.comm hA s, l.add hA hp hq ha]
  comm {A p q} hA hp hq := by
    have b := dc.step hA hp
    have c := dc.step hA hq
    have e : A + p.wt + q.wt = A + q.wt + p.wt := add_right_comm ..
    refine sep hA (dc.step b hq) ((t.on b hq).comp (t.on hA hp))
      (by rw [e]; exact (t.on c hp).comp (t.on hA hq)) ?_ ?_
    · intro V f l h
      rw [← paste (h.comm hA hp) (h.comm b hq), ← paste (h.comm hA hq) (h.comm c hp), e, l.comm hA hp hq]
    · intro V f l h
      rw [paste (h.comm hA hp) (h.comm b hq), e, paste (h.comm hA hq) (h.comm c hp), l.comm hA hp hq]

theorem markLaws_test [T.BasicLaws] (dc : D.Closed) (pc : D.MarkClosed P)
    (t : W.Typed D) (u : W.MarkTyped D P m)
    (sep : ∀ ⦃A B a b⦄, D.Valid A → D.Valid B →
      (a :ₒ W.X A ⟶ W.X B) → (b :ₒ W.X A ⟶ W.X B) →
      (∀ ⦃V : WallRep C J⦄ ⦃n f⦄, V.MarkLaws D P n →
        V.Hom D W f → MarkMap.Intertwine n D P m f → a ⊚ f A = b ⊚ f A) →
      (∀ ⦃V : WallRep C J⦄ ⦃n f⦄, V.MarkLaws D P n →
        W.Hom D V f → m.Intertwine D P n f → f B ⊚ a = f B ⊚ b) →
      a = b) :
    W.MarkLaws D P m where
  on := u.on
  one {A} hA := by
    refine sep hA hA (by simpa only [add_zero] using u.on hA pc.zero T.one_mem) (by wt) ?_ ?_
    · intro V n f l h i
      rw [← i hA pc.zero T.one_mem, l.one hA, add_zero, comp_id (h.on hA).src, id_comp (h.on hA).tgt]
    · intro V n f l h i
      have := i hA pc.zero T.one_mem
      rw [l.one hA, add_zero, id_comp (h.on hA).tgt] at this
      rw [this, comp_id (h.on hA).src]
  add {A H s v} hA hH hs hv := by
    have w := (T.H H).add_mem hs hv
    have us := u.on hA hH hs
    have uv := u.on hA hH hv
    refine sep hA (pc.valid hA hH) (u.on hA hH w) (by wt) ?_ ?_
    · intro V n f l h i
      have ls := l.on hA hH hs
      have lv := l.on hA hH hv
      rwₒ [← i hA hH w, l.add hA hH hs hv, comp_add, add_comp, i hA hH hs, i hA hH hv]
    · intro V n f l h i
      have ls := l.on hA hH hs
      have lv := l.on hA hH hv
      rwₒ [i hA hH w, l.add hA hH hs hv, add_comp, comp_add, i hA hH hs, i hA hH hv]
  mul {A H K s v} hA hH hK hs hv := by
    have w : v * s ∈ T.H (H + K) := mul_comm s v ▸ T.mul_mem hs hv
    have a := pc.add hH hK
    have b := pc.valid hA hH
    refine sep hA (pc.valid hA a) (u.on hA a w)
      (by rw [← add_assoc]; exact (u.on b hK hv).comp (u.on hA hH hs)) ?_ ?_
    · intro V n f l h i
      rw [← i hA a w, l.mul hA hH hK hs hv, ← add_assoc]
      exact paste (i hA hH hs) (i b hK hv)
    · intro V n f l h i
      rw [i hA a w, l.mul hA hH hK hs hv, ← add_assoc]
      exact (paste (i hA hH hs) (i b hK hv)).symm
  comm {A H s p} hA hH hs hp := by
    have b := dc.step hA hp
    have c := pc.valid hA hH
    have e : A + p.wt + H = A + H + p.wt := add_right_comm ..
    refine sep hA (pc.valid b hH) ((u.on b hH hs).comp (t.on hA hp))
      (by rw [e]; exact (t.on c hp).comp (u.on hA hH hs)) ?_ ?_
    · intro V n f l h i
      rw [← paste (h.comm hA hp) (i b hH hs), ← paste (i hA hH hs) (h.comm c hp), e, l.comm hA hH hs hp]
    · intro V n f l h i
      rw [paste (h.comm hA hp) (i b hH hs), e, paste (i hA hH hs) (h.comm c hp), l.comm hA hH hs hp]

theorem markLinear_test [T.BasicLaws] [C.Linear KB] (h0 : P 0) (u : W.MarkTyped D P m)
    (sep : ∀ ⦃A a b⦄, D.Valid A →
      (a :ₒ W.X A ⟶ W.X A) → (b :ₒ W.X A ⟶ W.X A) →
      (∀ ⦃V : WallRep C J⦄ ⦃n f⦄, V.MarkLinear D n →
        V.Hom D W f → MarkMap.Intertwine n D P m f → a ⊚ f A = b ⊚ f A) →
      (∀ ⦃V : WallRep C J⦄ ⦃n f⦄, V.MarkLinear D n →
        W.Hom D V f → m.Intertwine D P n f → f A ⊚ a = f A ⊚ b) →
      a = b) :
    W.MarkLinear D m := by
  intro A hA x
  refine sep hA (by simpa only [add_zero] using u.on hA h0 (T.scalar_mem x)) (sca_on ..) ?_ ?_
  · intro V n f l h i
    rw [← i hA h0 (T.scalar_mem x), add_zero, l hA, sca_comp _ (h.on hA).tgt, comp_sca _ (h.on hA).src]
  · intro V n f l h i
    have := i hA h0 (T.scalar_mem x)
    rw [add_zero, l hA] at this
    rw [this, sca_comp _ (h.on hA).tgt, comp_sca _ (h.on hA).src]

namespace Hom

theorem laws_epi (h : W.Hom D W' f) (e : ∀ ⦃A⦄, D.Valid A → (f A).Epi)
    (dc : D.Closed) (t : W'.Typed D) (l : W.Laws D) :
    W'.Laws D := by
  apply laws_test dc t
  intro A B a b hA hB ta tb ep mo
  have := h.on hA
  exact (e hA).cancel (by wt) (by wt) (ep l h)

theorem markLaws_epi [T.BasicLaws]
    (h : W.Hom D W' f) (e : ∀ ⦃A⦄, D.Valid A → (f A).Epi)
    (i : m.Intertwine D P m' f)
    (dc : D.Closed) (pc : D.MarkClosed P)
    (t : W'.Typed D) (u : W'.MarkTyped D P m') (l : W.MarkLaws D P m) :
    W'.MarkLaws D P m' := by
  apply markLaws_test dc pc t u
  intro A B a b hA hB ta tb ep mo
  have := h.on hA
  exact (e hA).cancel (by wt) (by wt) (ep l h i)

theorem markLinear_epi [T.BasicLaws] [C.Linear KB]
    (h : W.Hom D W' f) (e : ∀ ⦃A⦄, D.Valid A → (f A).Epi)
    (i : m.Intertwine D P m' f)
    (h0 : P 0) (u : W'.MarkTyped D P m') (l : W.MarkLinear D m) :
    W'.MarkLinear D m' := by
  apply markLinear_test h0 u
  intro A a b hA ta tb ep mo
  have := h.on hA
  exact (e hA).cancel (by wt) (by wt) (ep l h i)

theorem laws_mono (h : W.Hom D W' f) (e : ∀ ⦃A⦄, D.Valid A → (f A).Mono)
    (dc : D.Closed) (t : W.Typed D) (l : W'.Laws D) :
    W.Laws D := by
  apply laws_test dc t
  intro A B a b hA hB ta tb ep mo
  have := h.on hB
  exact (e hB).cancel (by wt) (by wt) (mo l h)

theorem markLaws_mono [T.BasicLaws]
    (h : W.Hom D W' f) (e : ∀ ⦃A⦄, D.Valid A → (f A).Mono)
    (i : m.Intertwine D P m' f)
    (dc : D.Closed) (pc : D.MarkClosed P)
    (t : W.Typed D) (u : W.MarkTyped D P m) (l : W'.MarkLaws D P m') :
    W.MarkLaws D P m := by
  apply markLaws_test dc pc t u
  intro A B a b hA hB ta tb ep mo
  have := h.on hB
  exact (e hB).cancel (by wt) (by wt) (mo l h i)

theorem markLinear_mono [T.BasicLaws] [C.Linear KB]
    (h : W.Hom D W' f) (e : ∀ ⦃A⦄, D.Valid A → (f A).Mono)
    (i : m.Intertwine D P m' f)
    (h0 : P 0) (u : W.MarkTyped D P m) (l : W'.MarkLinear D m') :
    W.MarkLinear D m := by
  apply markLinear_test h0 u
  intro A a b hA ta tb ep mo
  have := h.on hA
  exact (e hA).cancel (by wt) (by wt) (mo l h i)

private theorem nz_of_epi (h : W.Hom D W' f) (hA : D.Valid A)
    (e : (f A).Epi) (nz : (W'.X A).full ≠ ⊥) : (W.X A).full ≠ ⊥ := by
  intro eq
  apply nz
  rw [← (h.on hA).tgt, ← e.im, ← map_full (h.on hA).src, eq, map_bot]

private theorem fill (h : W.Hom D W' f) (hB : D.Valid B) (e : (f B).Epi)
    {a b a' b' u v : C.Arr}
    (ha : a'.tgt = W'.X B) (hb : b'.tgt = W'.X B)
    (ca : f B ⊚ a = a' ⊚ u) (cb : f B ⊚ b = b' ⊚ v)
    (s : a.im ⊔ b.im = (W.X B).full) :
    a'.im ⊔ b'.im = (W'.X B).full := by
  apply le_antisymm (sup_le (by wt) (by wt))
  rw [← (h.on hB).tgt, ← e.im, ← map_full (h.on hB).src, ← s, map_sup, ← im_comp, ← im_comp, ca, cb]
  exact sup_le_sup (im_comp_le_im ..) (im_comp_le_im ..)

end Hom

theorem cover_test (dc : D.Closed) (t : W.Typed D)
    (sep : ∀ ⦃A B⦄, D.Valid A → D.Valid B → (W.X A).full ≠ ⊥ →
      ∃ V : WallRep C J, ∃ f, V.Cover D ∧ V.Hom D W f ∧ (f A).Epi ∧ (f B).Epi) :
    W.Cover D := by
  intro A p q hA hp hq ha nz
  have h1 := dc.step hA hp
  have h2 := dc.step hA hq
  have hb := dc.step h1 hq
  obtain ⟨V, f, c, h, ea, eb⟩ := sep hA hb nz
  have e := add_right_comm A p.wt q.wt
  have sq := h.comm h2 hp
  have tq := (t.on h2 hp).tgt
  rw [← e] at sq tq
  exact h.fill hb eb (t.on h1 hq).tgt tq (h.comm h1 hq) sq (c hA hp hq ha (h.nz_of_epi hA ea nz))

theorem markCover_test (pc : D.MarkClosed P) (t : W.MarkTyped D P m)
    (sep : ∀ ⦃A B⦄, D.Valid A → D.Valid B → (W.X A).full ≠ ⊥ →
      ∃ V : WallRep C J, ∃ n f, V.MarkCover D P n ∧ V.Hom D W f ∧
        MarkMap.Intertwine n D P m f ∧ (f A).Epi ∧ (f B).Epi) :
    W.MarkCover D P m := by
  intro A H s v hA hH hS hp nz
  have h1 := pc.valid hA hH
  have hb := pc.valid h1 hH
  obtain ⟨V, n, f, c, h, i, ea, eb⟩ := sep hA hb nz
  exact h.fill hb eb (t.on h1 hH hp.right).tgt (t.on h1 hH hp.left).tgt
    (i h1 hH hp.right) (i h1 hH hp.left) (c hA hH hS hp (h.nz_of_epi hA ea nz))

theorem Hom.cover (h : W.Hom D W' f) (e : ∀ ⦃A⦄, D.Valid A → (f A).Epi)
    (dc : D.Closed) (t : W'.Typed D) (c : W.Cover D) : W'.Cover D := by
  apply cover_test dc t
  exact fun _ _ a b _ => ⟨_, _, c, h, e a, e b⟩

theorem Hom.markCover (h : W.Hom D W' f) (e : ∀ ⦃A⦄, D.Valid A → (f A).Epi)
    (i : m.Intertwine D P m' f) (pc : D.MarkClosed P) (u : W'.MarkTyped D P m')
    (c : W.MarkCover D P m) : W'.MarkCover D P m' := by
  apply markCover_test pc u
  exact fun _ _ a b _ => ⟨_, _, _, c, h, i, e a, e b⟩

namespace Iso

variable (h : W.Iso D W' f)
include h

theorem epi (hA : D.Valid A) : (f A).Epi := (h.iso hA).epi
theorem mono (hA : D.Valid A) : (f A).Mono := (h.iso hA).mono

theorem laws (dc : D.Closed) (t : W'.Typed D) (l : W.Laws D) : W'.Laws D :=
  h.toHom.laws_epi (fun _ => h.epi) dc t l

theorem cover (dc : D.Closed) (t : W'.Typed D) (c : W.Cover D) : W'.Cover D :=
  h.toHom.cover (fun _ => h.epi) dc t c

theorem markLaws [T.BasicLaws] (i : m.Intertwine D P m' f)
    (dc : D.Closed) (pc : D.MarkClosed P)
    (t : W'.Typed D) (u : W'.MarkTyped D P m') (l : W.MarkLaws D P m) :
    W'.MarkLaws D P m' :=
  h.toHom.markLaws_epi (fun _ => h.epi) i dc pc t u l

theorem markCover (i : m.Intertwine D P m' f)
    (pc : D.MarkClosed P) (u : W'.MarkTyped D P m')
    (c : W.MarkCover D P m) : W'.MarkCover D P m' :=
  h.toHom.markCover (fun _ => h.epi) i pc u c

theorem markLinear [T.BasicLaws] [C.Linear KB] (i : m.Intertwine D P m' f)
    (h0 : P 0) (u : W'.MarkTyped D P m')
    (l : W.MarkLinear D m) : W'.MarkLinear D m' :=
  h.toHom.markLinear_epi (fun _ => h.epi) i h0 u l

end Iso

end OAI.NumberTheory.BSD.RADCOM.WallRep
