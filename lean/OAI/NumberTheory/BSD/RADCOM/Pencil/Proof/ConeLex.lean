module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Proof.Descent

/-!
# Extension proof: pencils on cones

After reaching a high tail, the pencil lift and kernel rules for
tower sections imply the Lex rule on cones.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Pen.Proof

open HMat Sheet

variable {T : Tower} {C : Sheet} {F : Pen T C}
  {D : Set (HMat ℕ)} {X : C.Ob} {u v d : HMat ℕ}
  {s t a b a' b' : T.A} {x y z : Legs T C}

/-- Lex pencil rule on cones. -/
structure Koszul (F : Pen T C) (D : Set (HMat ℕ))
    (u d : HMat ℕ) (s t : T.A) : Prop extends T.Pencil d s t where
  cancel {X : C.Ob} {x y : Legs T C} :
    Cone F D X u x → Cone F D X u y →
    EqCone D (u+d) (move x s) (move y s) →
    EqCone D (u+d) (move x t) (move y t) →
    EqCone D u x y
  lift {X : C.Ob} {x y : Legs T C} :
    Cone F D X (u+d) x → Cone F D X (u+d) y →
    EqCone D (u+d+d) (move x t) (move y s) →
    ∃ z, Cone F D X u z ∧ EqCone D (u+d) (move z s) x ∧ EqCone D (u+d) (move z t) y

theorem Cone.zero_apply (hx : Cone F D X u x) (hv : v ∈ D) (e : C.El) :
    x v 0 e = 0 := by
  have h0 := Submodule.zero_mem (T.H (v-u))
  have ha := hx.add hv h0 h0
  rw [add_zero] at ha
  have h := Arr.congr_apply ha e
  rwₒ [Arr.add_apply] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

variable [T.Laws]

/-- Two decompositions differ by a Koszul relation. -/
theorem change_split (p : T.Pencil d s t)
    (ha : a ∈ T.H (v-(u+d))) (hb : b ∈ T.H (v-(u+d)))
    (ha' : a' ∈ T.H (v-(u+d))) (hb' : b' ∈ T.H (v-(u+d)))
    (e : a*s+b*t = a'*s+b'*t) :
    ∃ k ∈ T.H (v-(u+d+d)), a = a'+k*t ∧ b' = k*s+b := by
  have eq : s*(a-a') = t*(b'-b) := by
    rw [mul_comm s, mul_comm t, sub_mul, sub_mul, sub_eq_sub_iff_add_eq_add]
    rwa [add_comm (b'*t)]
  obtain ⟨k,hk,r₁,r₂⟩ := T.pencil_kernel p
    (Submodule.sub_mem _ hb' hb) (Submodule.sub_mem _ ha ha') eq
  rw [← sub_sub]
  rw [mul_comm t] at r₂
  rw [mul_comm s] at r₁
  exact ⟨k,hk,sub_eq_iff_eq_add'.mp r₂,sub_eq_iff_eq_add.mp r₁⟩

theorem eval_split (p : T.Pencil d s t)
    (hx : Cone F D X (u+d) x) (hy : Cone F D X (u+d) y)
    (he : EqCone D (u+d+d) (move x t) (move y s))
    (hv : v ∈ D)
    (ha : a ∈ T.H (v-(u+d))) (hb : b ∈ T.H (v-(u+d)))
    (ha' : a' ∈ T.H (v-(u+d))) (hb' : b' ∈ T.H (v-(u+d)))
    (e : a*s+b*t = a'*s+b'*t) :
    x v a + y v b = x v a' + y v b' := by
  obtain ⟨k,hk,rfl,rfl⟩ := change_split p ha hb ha' hb' e
  have eq : x v (k*t) = y v (k*s) := he.eq hv hk
  have hkt := T.comp_mem hk (p.right_at (u+d))
  have hks := T.comp_mem hk (p.left_at (u+d))
  rw [hx.add hv ha' hkt, hy.add hv hks hb, eq]
  have := hx.on hv ha'
  have := hy.on hv hks
  have := hy.on hv hb
  refine Arr.ext (by wt) (by wt) (fun z => ?_)
  rwₒ [Arr.add_apply, Arr.add_apply, Arr.add_apply, Arr.add_apply, add_assoc]

/-- If the whole domain is high enough, prove pencil rule directly. -/
theorem koszul_high (p : T.Pencil d s t) (hs : d.Step)
    (high : ∀ v ∈ D, u+d+d+d ≤ v) :
    Koszul F D u d s t where
  toPencil := p
  cancel {X x y} hx hy es et := by
    refine ⟨?_⟩
    intro v f hv hf
    obtain ⟨a,ha,b,hb,rfl⟩ := high_lift p hs (high v hv) hf
    have ha' := T.comp_mem ha (p.left_at u)
    have hb' := T.comp_mem hb (p.right_at u)
    rw [hx.add hv ha' hb', hy.add hv ha' hb']
    exact congrArg₂ (· + ·) (es.eq hv ha) (et.eq hv hb)
  lift {X x y} hx hy he := by
    have ex : ∀ v ∈ D, ∀ f ∈ T.H (v-u),
        ∃ c, (c :ₒ X ⟶ F.obj v) ∧
        ∀ a ∈ T.H (v-(u+d)), ∀ b ∈ T.H (v-(u+d)), f = a*s+b*t → c = x v a + y v b := by
      intro v hv f hf
      obtain ⟨a,ha,b,hb,rfl⟩ := high_lift p hs (high v hv) hf
      exact ⟨x v a + y v b,⟨(hx.on hv ha).src,(hx.on hv ha).tgt⟩,fun _ ha' _ hb' =>
        eval_split p hx hy he hv ha hb ha' hb'⟩
    let : Nonempty C.Arr := ⟨X.id⟩
    choose! z hz hz' using ex
    refine ⟨z,⟨fun hv hf => hz _ hv _ hf, ?_, ?_⟩, ⟨?_⟩, ⟨?_⟩⟩
    · intro v f g hv hf hg
      obtain ⟨a,ha,b,hb,rfl⟩ := high_lift p hs (high v hv) hf
      obtain ⟨a',ha',b',hb',rfl⟩ := high_lift p hs (high v hv) hg
      rw [hz' _ hv _ hf _ ha _ hb rfl, hz' _ hv _ hg _ ha' _ hb' rfl,
        hz' _ hv _ (Submodule.add_mem _ hf hg)
          _ (Submodule.add_mem _ ha ha') _ (Submodule.add_mem _ hb hb')
          (by rw [add_mul, add_mul, add_add_add_comm]),
        hx.add hv ha ha', hy.add hv hb hb']
      have := hx.on hv ha
      have := hx.on hv ha'
      have := hy.on hv hb
      have := hy.on hv hb'
      refine Arr.ext (by wt) (by wt) (fun e => ?_)
      rwₒ [Arr.add_apply, Arr.add_apply, Arr.add_apply,
        Arr.add_apply, Arr.add_apply, Arr.add_apply, add_add_add_comm]
    · intro v w f g hv hw hf hg
      obtain ⟨a,ha,b,hb,rfl⟩ := high_lift p hs (high v hv) hf
      have := hx.on hv ha
      have := hy.on hv hb
      rwₒ [hz' _ hv _ hf _ ha _ hb rfl, Arr.comp_add,
        hx.comp hv hw ha hg, hy.comp hv hw hb hg,
        hz' _ hw _ (T.comp_mem hg hf) _ (T.comp_mem hg ha) _ (T.comp_mem hg hb)
          (by rw [mul_add, mul_assoc, mul_assoc])]
    · intro v a hv ha
      have h0 := Submodule.zero_mem (T.H (v-(u+d)))
      rw [move, hz' _ hv _ (T.comp_mem ha (p.left_at u)) _ ha _ h0 (by simp)]
      have := hx.on hv ha
      have := hy.on hv h0
      refine Arr.ext (by wt) (by wt) (fun e => ?_)
      rwₒ [Arr.add_apply, hy.zero_apply hv, add_zero]
    · intro v b hv hb
      have h0 := Submodule.zero_mem (T.H (v-(u+d)))
      rw [move, hz' _ hv _ (T.comp_mem hb (p.right_at u)) _ h0 _ hb (by simp)]
      have := hx.on hv h0
      have := hy.on hv hb
      refine Arr.ext (by wt) (by wt) (fun e => ?_)
      rwₒ [Arr.add_apply, hx.zero_apply hv, zero_add]

theorem Reach.koszul (h : Reach F D) (k : Koszul F D u d s t) :
    Koszul F F.dom u d s t where
  toPencil := k.toPencil
  cancel hx hy es et := h.eq hx hy (k.cancel (hx.mono h.sub) (hy.mono h.sub)
    (es.mono h.sub) (et.mono h.sub))
  lift hx hy he := by
    obtain ⟨z,hz,es,et⟩ := k.lift (hx.mono h.sub) (hy.mono h.sub) (he.mono h.sub)
    obtain ⟨w,hw,ew⟩ := h.extend hz
    have hs := k.left_at u
    have ht := k.right_at u
    exact ⟨w,hw,
      h.eq (hw.move hs) hx ((ew.move hs).trans es),
      h.eq (hw.move ht) hy ((ew.move ht).trans et)⟩

theorem koszul (hf : F.RawLex) (hu : u.Width F.supp)
    (hon : d.On F.supp) (hs : d.Step) (p : T.Pencil d s t) :
    Koszul F F.dom u d s t :=
  (reach_tail hf (u+d+d+d) (((hu.on.add hon).add hon).add hon)).koszul
    (koszul_high p hs (fun _ hv => hv.2))

/-! ## Cone equalizers

Although cones have infinitely many legs, equality between two cones
is tested by a single cut on the source. -/

omit [T.Laws] in
theorem diff_kernel {Y Z : C.Ob} {f g h : C.Arr}
    (hf : f :ₒ X ⟶ Y) (hg : g :ₒ X ⟶ Y) (hh : h :ₒ Z ⟶ X) :
    f ⊚ h = g ⊚ h ↔ h.im ≤ (f-g).ker := by
  constructor
  · intro e y hy
    obtain ⟨x,-,rfl⟩ := Arr.mem_im.mp hy
    refine Arr.mem_ker.mpr ⟨by wt,?_⟩
    rwₒ [Arr.sub_apply, sub_eq_zero]
    exact Arr.congr_apply e x
  · intro e
    refine Arr.ext (by wt) (by wt) (fun x => ?_)
    have hx := (Arr.mem_ker.mp (e (h.apply_mem_im x))).2
    rwₒ [Arr.sub_apply, sub_eq_zero] at hx
    exact hx

theorem eqCone_of_one (hx : Cone F D X u x) (hy : Cone F D X u y) (hu : u ∈ D) :
    EqCone D u x y ↔ x u 1 = y u 1 := by
  refine ⟨fun h => h.eq hu (T.one_at u), fun h => ⟨?_⟩⟩
  intro v f hv hf
  rw [← hx.one hu hv hf, ← hy.one hu hv hf, h]

def HasTest (F : Pen T C) (u : HMat ℕ) : Prop :=
  ∀ X x y, Cone F F.dom X u x → Cone F F.dom X u y →
    ∃ U : C.Cut, U ≤ X.full ∧ ∀ Z f, (f :ₒ Z ⟶ X) →
      (EqCone F.dom u (pre x f) (pre y f) ↔ f.im ≤ U)

theorem Koszul.hasTest (k : Koszul F F.dom u d s t) (ih : HasTest F (u+d)) :
    HasTest F u := by
  intro X x y hx hy
  have hs := k.left_at u
  have ht := k.right_at u
  obtain ⟨U,hU,h⟩ := ih X _ _ (hx.move hs) (hy.move hs)
  obtain ⟨V,-,i⟩ := ih X _ _ (hx.move ht) (hy.move ht)
  refine ⟨U ⊓ V, inf_le_left.trans hU, fun Z f hf => ?_⟩
  rw [le_inf_iff, ← h Z f hf, ← i Z f hf]
  exact ⟨fun e => ⟨e.move hs, e.move ht⟩,
    fun e => k.cancel (hx.pre hf) (hy.pre hf) e.1 e.2⟩

theorem hasTest [Steps] (hf : F.RawLex) (hu : u.Width F.supp) : HasTest F u := by
  refine descend_all hf (HasTest F) ?_ ?_ ?_ u hu
  · intro he u X x y _ _
    refine ⟨X.full, le_rfl, fun Z f hf => ⟨fun _ => by wt, fun _ => ⟨?_⟩⟩⟩
    intro v _ hv
    rw [he] at hv
    exact hv.elim
  · intro u hu X x y hx hy
    have hx' := hx.on hu (T.one_at u)
    have hy' := hy.on hu (T.one_at u)
    exact ⟨(x u 1 - y u 1).ker, by wt, fun Z f hf =>
      (eqCone_of_one (hx.pre hf) (hy.pre hf) hu).trans (diff_kernel hx' hy' hf)⟩
  · intro _ _ _ _ hu hon hs p
    exact (koszul hf hu hon hs p).hasTest

omit [T.Laws] in
theorem HasTest.equalizer [C.Reg] (h : HasTest F u)
    (hx : Cone F F.dom X u x) (hy : Cone F F.dom X u y) :
    ∃ Z i, (i :ₒ Z ⟶ X) ∧ i.Mono ∧ EqCone F.dom u (pre x i) (pre y i) ∧
      ∀ A f, (f :ₒ A ⟶ X) → EqCone F.dom u (pre x f) (pre y f) →
        ∃ g, (g :ₒ A ⟶ Z) ∧ i ⊚ g = f := by
  obtain ⟨U,hU,eq⟩ := h X x y hx hy
  have hi := X.incl_on U
  have hm := X.mono_incl U
  have he := Ob.im_incl hU
  refine ⟨_,_,hi,hm,(eq _ _ hi).mpr he.le,?_⟩
  intro A f hf ef
  obtain ⟨g,hg,e⟩ := (Arr.exists_comp_eq_iff hm (by wt)).mpr (((eq A f hf).mp ef).trans he.ge)
  exact ⟨g,by wt,e⟩

end OAI.NumberTheory.BSD.RADCOM.Pen.Proof
