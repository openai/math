module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Pen.Proof

open HMat Sheet

section
variable {S : Finset ℕ} {P : HMat ℕ → Prop}

/-- Axis descent. It suffices to prove `P` for high widths and to
propagate down along uniformly chosen axis steps. -/
theorem axis_descent {a : HMat ℕ} (ha : a.On S)
    (high : ∀ v, a ≤ v → P v)
    (step : ∀ i ∈ S, ∃ q : ℚ, 0 < q ∧ ∀ v, P (v + q • diagId {i}) → P v)
    (u : HMat ℕ) (hu : u.On S) : P u := by
  obtain ⟨r, -, hr⟩ := bound_diag (ha.sub hu)
  suffices aux : ∀ I ⊆ S, ∃ d : HMat ℕ, r • diagId I ≤ d ∧ ∀ v, P (v+d) → P v by
    obtain ⟨d, hd, h⟩ := aux S (Finset.Subset.refl _)
    exact h u (high _ (sub_le_iff_le_add'.mp (hr.trans hd)))
  intro I hIS
  induction I using Finset.induction_on with
  | empty =>
    exact ⟨0, by simp, by simp⟩
  | @insert i I hi ih =>
    obtain ⟨hiS, hIS⟩ := Finset.insert_subset_iff.mp hIS
    obtain ⟨d, hd, h⟩ := ih hIS
    obtain ⟨q, hq, hq'⟩ := step i hiS
    obtain ⟨n : ℕ, hn⟩ := exists_nat_gt (r/q)
    refine ⟨d + n • (q • diagId {i}), ?_, ?_⟩
    · rw [← Finset.union_singleton, diagId_union (Finset.disjoint_singleton_right.mpr hi),
        smul_add, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
      exact add_le_add hd (smul_le_smul_of_nonneg_right ((div_lt_iff₀ hq).mp hn).le (diagId_nonneg _))
    · intro v
      clear hn
      induction n with
      | zero => simpa using h v
      | succ n ih =>
        rw [succ_nsmul, ← add_assoc d, ← add_assoc v]
        exact fun he => ih (hq' _ he)

end

variable {T : Tower} {C : Sheet} {X : C.Ob} {F : Pen T C}
  {D : Set (HMat ℕ)} {u d : HMat ℕ} {s t : T.A}

/-! ## Arrow test for a pencil -/

theorem col_cancel (h : F.LexAt u d s t) {a b : C.Arr}
    (ha : a :ₒ X ⟶ F.obj u) (hb : b :ₒ X ⟶ F.obj u)
    (hs : F.map u (u+d) s ⊚ a = F.map u (u+d) s ⊚ b)
    (ht : F.map u (u+d) t ⊚ a = F.map u (u+d) t ⊚ b) :
    a = b := by
  apply h.mono.cancel (by wt) (by wt)
  rwₒ [col, Arr.pair_comp, Arr.pair_comp, hs, ht]

theorem pair_ker {a b : C.Arr}
    (ha : a :ₒ X ⟶ F.obj (u+d)) (hb : b :ₒ X ⟶ F.obj (u+d)) :
    (a.pair b).im ≤ (F.row u d s t).ker ↔
    F.map (u+d) (u+d+d) t ⊚ a = F.map (u+d) (u+d+d) s ⊚ b := by
  constructor
  · intro h
    refine Arr.ext (by wt) (by wt) (fun x => ?_)
    have hx := (Arr.mem_ker.mp (h ((a.pair b).apply_mem_im x))).2
    rwa [ha.pair_apply hb, row_zip_eq_zero] at hx
  · intro h z hz
    obtain ⟨x,-,rfl⟩ := Arr.mem_im.mp hz
    refine Arr.mem_ker.mpr ⟨by wt, ?_⟩
    rw [ha.pair_apply hb, row_zip_eq_zero]
    exact Arr.congr_apply h x

theorem col_lift (h : F.LexAt u d s t) {a b : C.Arr}
    (ha : a :ₒ X ⟶ F.obj (u+d)) (hb : b :ₒ X ⟶ F.obj (u+d))
    (he : F.map (u+d) (u+d+d) t ⊚ a = F.map (u+d) (u+d+d) s ⊚ b) :
    ∃ g, (g :ₒ X ⟶ F.obj u) ∧
      F.map u (u+d) s ⊚ g = a ∧ F.map u (u+d) t ⊚ g = b := by
  have hker := (pair_ker ha hb).mpr he
  rw [← h.exact.eq] at hker
  obtain ⟨g,hg,e⟩ := (Arr.exists_comp_eq_iff h.mono (by wt)).mpr hker
  refine ⟨g,by wt,?_,?_⟩
  · rwₒ [← F.fst_col u d s t, Arr.comp_assoc, e, Arr.fst_comp_pair]
  · rwₒ [← F.snd_col u d s t, Arr.comp_assoc, e, Arr.snd_comp_pair]

section
variable [C.Reg]

theorem test_mono {X : C.Ob} {f : C.Arr} (hf : f.src = X)
    (test : ∀ Z a b, (a :ₒ Z ⟶ X) → (b :ₒ Z ⟶ X) → f ⊚ a = f ⊚ b → a = b) :
    f.Mono := by
  subst X
  have hi := f.src.incl_on f.ker
  have im := Ob.im_incl f.ker_le_full
  exact im.symm.trans ((Arr.eq_zero_iff_im hi).mp (test _ _ _ hi (by wt) (by
    rw [Arr.comp_zero]
    exact (Arr.comp_eq_zero_iff hi.tgt).mpr im.le)))

theorem test_lex (hf : F.Act) (hu : u ∈ F.dom) (hv : u+d ∈ F.dom)
    (hw : u+d+d ∈ F.dom) (p : T.Pencil d s t)
    (cancel : ∀ X a b, (a :ₒ X ⟶ F.obj u) → (b :ₒ X ⟶ F.obj u) →
      F.map u (u+d) s ⊚ a = F.map u (u+d) s ⊚ b →
      F.map u (u+d) t ⊚ a = F.map u (u+d) t ⊚ b → a = b)
    (lift : ∀ X a b, (a :ₒ X ⟶ F.obj (u+d)) → (b :ₒ X ⟶ F.obj (u+d)) →
      F.map (u+d) (u+d+d) t ⊚ a = F.map (u+d) (u+d+d) s ⊚ b →
      ∃ g, F.map u (u+d) s ⊚ g = a ∧ F.map u (u+d) t ⊚ g = b) :
    F.LexAt u d s t := by
  refine ⟨test_mono (F.src_col ..) ?_, by wt, le_antisymm ?_ ?_⟩
  · intro X a b ha hb he
    refine cancel X a b ha hb ?_ ?_
    · rw [← F.fst_col u d s t, Arr.comp_assoc, he, ← Arr.comp_assoc]
    · rw [← F.snd_col u d s t, Arr.comp_assoc, he, ← Arr.comp_assoc]
  · exact (pair_ker (F.map_on ..) (F.map_on ..)).mpr
      (hf.map_square hu hv hv hw (p.left_at u) (p.right_at u) (by simp))
  · have hi := (F.row u d s t).src.incl_on (F.row u d s t).ker
    have im := Ob.im_incl (F.row u d s t).ker_le_full
    suffices fac : ∀ X e, (e :ₒ X ⟶ (F.obj (u+d) ⊞ F.obj (u+d))) →
        e.im ≤ (F.row u d s t).ker → e.im ≤ (F.col u d s t).im by
      exact im.ge.trans (fac _ _ ⟨hi.src, by wt⟩ im.le)
    intro X e he hi
    let a := (F.obj (u+d)).fst (F.obj (u+d)) ⊚ e
    let b := (F.obj (u+d)).snd (F.obj (u+d)) ⊚ e
    have ha : a :ₒ X ⟶ F.obj (u+d) := by unfold a; wt
    have hb : b :ₒ X ⟶ F.obj (u+d) := by unfold b; wt
    have hab : a.pair b = e := Arr.pair_eta he.tgt
    obtain ⟨g,hg,hg'⟩ := lift X a b ha hb ((pair_ker ha hb).mp (by rwa [hab]))
    have heq : F.col u d s t ⊚ g = e := by rwₒ [col, Arr.pair_comp, hg, hg', hab]
    rw [← heq]
    exact Arr.im_comp_le_im ..

end

/-! ## Reachability -/

/-- A pencil which one can step along everywhere. -/
structure Uniform (F : Pen T C) (d : HMat ℕ) (s t : T.A) : Prop
    extends T.Pencil d s t where
  step {u : HMat ℕ} : u ∈ F.dom → u+d ∈ F.dom
  lex {u : HMat ℕ} : u ∈ F.dom → F.LexAt u d s t

/-- A subdomain that can be reached by chains of uniform steps,
in induction form. -/
structure Reach (F : Pen T C) (D : Set (HMat ℕ)) : Prop extends F.Act where
  sub : D ⊆ F.dom
  descend {P : HMat ℕ → Prop}
    (base : ∀ v ∈ D, P v)
    (step : ∀ v ∈ F.dom, ∀ d s t, Uniform F d s t → P (v+d) → P v) :
    ∀ v ∈ F.dom, P v

/-- A high tail. -/
def tail (F : Pen T C) (a : HMat ℕ) : Set (HMat ℕ) :=
  {v | v ∈ F.dom ∧ a ≤ v}

theorem reach_tail (hf : F.RawLex) (a : HMat ℕ) (ha : a.On F.supp) :
    Reach F (tail F a) where
  toAct := hf.toAct
  sub _ h := h.1
  descend {P} base step v hv := by
    apply axis_descent (P := fun u => u ∈ F.dom → P u) ha
      (fun u h hu => base u ⟨hu,h⟩) ?_ v (hf.width hv).on hv
    intro i hi
    obtain ⟨q,s,t,hq,p,h⟩ := hf.exists_lex hi
    have e : Uniform F _ s t := ⟨p, fun hu => hf.step hu hi hq.le, h _⟩
    exact ⟨q,hq,fun u ih hu => step u hu _ _ _ e (ih (e.step hu))⟩

theorem reach_cofinal [Steps] [T.Laws] (hf : F.Lex) (hD : D ⊆ F.dom)
    (hc : Cofinal F.supp D) : Reach F D where
  toAct := hf.toAct
  sub := hD
  descend {P} base step v hv := by
    obtain ⟨w,hw,-,h⟩ := hc v (hf.width hv)
    refine hf.walk_down hv (hD hw) h (base w hw) ?_
    intro u hu d hon hs
    obtain ⟨s,t,p⟩ := T.exists_pencil hs
    exact step u hu d s t ⟨p, fun hu => hf.add_step hu hon hs, fun hu => hf.lexAt hu hon hs p⟩

/-- Arrows are detected in the reached domain. -/
theorem Reach.detect [T.Laws] (h : Reach F D) (hu : u ∈ F.dom) {a b : C.Arr}
    (ha : a :ₒ X ⟶ F.obj u) (hb : b :ₒ X ⟶ F.obj u)
    (test : ∀ v ∈ D, ∀ s ∈ T.H (v-u), F.map u v s ⊚ a = F.map u v s ⊚ b) :
    a = b := by
  let P := fun u => ∀ a b, (a :ₒ X ⟶ F.obj u) → (b :ₒ X ⟶ F.obj u) →
    (∀ v ∈ D, ∀ s ∈ T.H (v-u), F.map u v s ⊚ a = F.map u v s ⊚ b) → a = b
  refine h.descend (P := P) ?_ ?_ u hu a b ha hb test
  · intro u hu a b ha hb test
    have e := test u hu 1 (T.one_at u)
    rwa [h.map_one (h.sub hu), Arr.id_comp ha.tgt, Arr.id_comp hb.tgt] at e
  · intro u hu d s t p ih a b ha hb test
    have sq (r) (hr : r ∈ T.H (u+d-u)) :
        F.map u (u+d) r ⊚ a = F.map u (u+d) r ⊚ b := by
      refine ih _ _ (by wt) (by wt) ?_
      intro v hv g hg
      rw [← Arr.comp_assoc, ← Arr.comp_assoc, h.map_comp hu (p.step hu) (h.sub hv) hr hg]
      exact test v hv _ (T.comp_mem hg hr)
    exact col_cancel (p.lex hu) ha hb (sq s (p.left_at u)) (sq t (p.right_at u))

/-- To prove something at every width, start on the grid
(or handle empty grid), and descend by arbitrary pencils. -/
theorem descend_all [Steps] [T.Laws] (hf : F.RawLex) (P : HMat ℕ → Prop)
    (empty : F.dom = ∅ → ∀ u, P u)
    (base : ∀ u ∈ F.dom, P u)
    (step : ∀ u d : HMat ℕ, ∀ s t, u.Width F.supp → d.On F.supp → d.Step →
      T.Pencil d s t → P (u+d) → P u)
    (v : HMat ℕ) (hv : v.Width F.supp) : P v := by
  rcases Set.eq_empty_or_nonempty F.dom with he | he
  · exact empty he v
  obtain ⟨w,hw,hw',h⟩ := hf.cofinal he v hv
  refine (domain_all F.supp).walk_down hv hw' h (base w hw) ?_
  intro u hu d hon hs
  obtain ⟨s,t,p⟩ := T.exists_pencil hs
  exact step u d s t hu hon hs p

theorem high_lift [T.Laws] (p : T.Pencil d s t) (hs : d.Step) {v : HMat ℕ}
    (hv : u+d+d+d ≤ v) {f : T.A} (hf : f ∈ T.H (v-u)) :
    ∃ a ∈ T.H (v-(u+d)), ∃ b ∈ T.H (v-(u+d)), f = a*s+b*t := by
  have h : (3 : ℝ) • d ≤ v-u := by
    rw [le_sub_iff_add_le', show (3 : ℝ) = 1+1+1 by norm_num, add_smul, add_smul, one_smul,
      ← add_assoc, ← add_assoc]
    exact hv
  obtain ⟨a,ha,b,hb,rfl⟩ := T.pencil_lift p hs hf ⟨3,by norm_num,h⟩
  rw [← sub_sub]
  exact ⟨a,ha,b,hb,by rw [mul_comm a, mul_comm b]⟩

end OAI.NumberTheory.BSD.RADCOM.Pen.Proof
