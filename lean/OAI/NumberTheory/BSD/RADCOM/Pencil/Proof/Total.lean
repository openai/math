module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Proof.Propagation

/-!
# Extension proof: the total section module

For a full Lex module F we take the product of the additive groups of
elements at all widths. We apply propagation to deduce Ex over the
upper hull from Ex for basic pencils on a grid.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Pen.Proof

open HMat Sheet

variable {T : Tower} {C : Sheet} {F : Pen T C}

class Full (F : Pen T C) : Prop where
  lex : F.Lex
  mem {u : HMat ℕ} : u.Width F.supp → u ∈ F.dom

def total (F : Pen T C) : AddSubgroup (HMat ℕ → C.El) where
  carrier := {x | ∀ u, x u ∈ (F.obj u).full ∧ (¬ u.Width F.supp → x u = 0)}
  zero_mem' u := ⟨Cut.zero_mem _,fun _ => rfl⟩
  add_mem' hx hy u := ⟨Cut.add_mem _ (hx u).1 (hy u).1,fun hu => by
    rw [Pi.add_apply, (hx u).2 hu, (hy u).2 hu, add_zero]⟩
  neg_mem' hx u := ⟨Cut.neg_mem _ (hx u).1,fun hu => by rw [Pi.neg_apply, (hx u).2 hu, neg_zero]⟩

def Total (F : Pen T C) := ↥(total F)

namespace Total

instance : AddCommGroup (Total F) := inferInstanceAs (AddCommGroup ↥(total F))
def val (x : Total F) : HMat ℕ → C.El := x.1
instance : CoeFun (Total F) (fun _ => HMat ℕ → C.El) := ⟨val⟩

variable {x y : Total F} {u v d : HMat ℕ} {s t : Op T F.supp}

theorem mem (x : Total F) (u) : x u ∈ (F.obj u).full := (x.2 u).1
theorem outside (x : Total F) (h : ¬ u.Width F.supp) : x u = 0 := (x.2 u).2 h

theorem ext (h : ∀ u, u.Width F.supp → x u = y u) : x = y := by
  refine Subtype.ext (funext fun u => ?_)
  by_cases hu : u.Width F.supp
  · exact h u hu
  · exact (x.outside hu).trans (y.outside hu).symm

theorem ext_add (hd : d.Width F.supp)
    (h : ∀ u, u.Width F.supp → x (u+d) = y (u+d)) : x = y :=
  ext (fun v hv => by simpa using h _ (hv.sub hd))

theorem zero_apply (u) : (0 : Total F) u = 0 := rfl
theorem add_apply (x y : Total F) (u) : (x+y) u = x u + y u := rfl

instance : SMul (Op T F.supp) (Total F) where
  smul s x := ⟨fun u => F.map (u-s.deg) u s.val (x (u-s.deg)), fun u => ⟨map_mem .., by
    intro hu
    have hu' : ¬ (u-s.deg).Width F.supp := fun h => hu (by simpa using h.add s.width)
    change F.map _ _ _ (x _) = 0
    rw [x.outside hu', map_zero]⟩⟩

theorem smul_apply (s : Op T F.supp) (x : Total F) (u) :
    (s • x) u = F.map (u-s.deg) u s.val (x (u-s.deg)) := rfl

theorem smul_add_at (u) (e : s.deg = d) (x : Total F) :
    (s • x) (u+d) = F.map u (u+d) s.val (x u) := by
  rw [smul_apply, e, add_sub_cancel_right]

open scoped Classical in
/-- Element in a single width. -/
def single {e : C.El} (hu : u.Width F.supp) (he : e ∈ (F.obj u).full) : Total F :=
  ⟨fun v => if v = u then e else 0, by
    intro v
    dsimp
    split
    · subst v; exact ⟨he,fun h => (h hu).elim⟩
    · exact ⟨Cut.zero_mem _,fun _ => rfl⟩⟩

theorem single_apply {e : C.El} (hu : u.Width F.supp) (he : e ∈ (F.obj u).full) :
    single hu he u = e := ite_eq_left rfl
theorem single_ne {e : C.El} (hu : u.Width F.supp) (he : e ∈ (F.obj u).full) (hne : v ≠ u) :
    single hu he v = 0 := ite_eq_right hne

open scoped Classical in
def project (u : HMat ℕ) (x : Total F) : Total F :=
  ⟨fun v => if v = u then x v else 0, by
    intro v
    dsimp
    split
    · exact x.2 v
    · exact ⟨Cut.zero_mem _,fun _ => rfl⟩⟩

theorem project_apply (u) (x : Total F) : project u x u = x u := ite_eq_left rfl
theorem project_ne (hne : v ≠ u) (x : Total F) : project u x v = 0 := ite_eq_right hne

theorem project_eq (u) (h : x u = y u) : project u x = project u y := by
  apply ext
  intro v _
  obtain rfl|hne := eq_or_ne v u
  · rw [project_apply, project_apply, h]
  · rw [project_ne hne, project_ne hne]

theorem project_single {e : C.El} (hu : u.Width F.supp) (he : e ∈ (F.obj u).full) :
    project u (single hu he) = single hu he := by
  apply ext
  intro v _
  obtain rfl|hne := eq_or_ne v u
  · exact project_apply ..
  · rw [project_ne hne, single_ne hu he hne]

def pr (u : HMat ℕ) : Total F →+ Total F where
  toFun := project u
  map_zero' := by
    apply ext
    intro v _
    obtain rfl|hne := eq_or_ne v u
    · exact project_apply ..
    · rw [project_ne hne, zero_apply]
  map_add' x y := by
    apply ext
    intro v _
    rw [add_apply]
    obtain rfl|hne := eq_or_ne v u
    · rw [project_apply, project_apply, project_apply, add_apply]
    · rw [project_ne hne, project_ne hne, project_ne hne, add_zero]

theorem project_smul (u) (s : Op T F.supp) (x : Total F) :
    project (u+s.deg) (s • x) = s • project u x := by
  apply ext_add s.width
  intro v _
  obtain rfl|hne := eq_or_ne v u
  · rw [project_apply, smul_add_at _ rfl, smul_add_at _ rfl, project_apply]
  · rw [project_ne (fun e => hne (add_right_cancel e)), smul_add_at _ rfl,
      project_ne hne, map_zero]

variable [T.Laws] [Full F]

instance : DistribMulAction (Op T F.supp) (Total F) where
  smul_zero s := ext (fun u _ => by rw [smul_apply, zero_apply, zero_apply, map_zero])
  smul_add s x y := ext (fun u _ => by
    rw [add_apply, smul_apply, smul_apply, smul_apply, add_apply, map_add])
  one_smul x := by
    apply ext
    intro u hu
    rw [smul_apply, Op.deg_one, Op.val_one, sub_zero, Full.lex.map_one (Full.mem hu)]
    exact Ob.id_apply (x.mem u)
  mul_smul s t x := by
    apply ext
    intro u hu
    rw [smul_apply, smul_apply, smul_apply, Op.val_mul, Op.deg_mul, ← sub_sub]
    have hv := hu.sub s.width
    rw [Full.lex.map_comp_apply (Full.mem (hv.sub t.width)) (Full.mem hv) (Full.mem hu)
          (by simpa using t.mem) (by simpa using s.mem)]

theorem reg (P : Pair d s t) : RegPair (Total F) s t where
  cancel {x y} hs ht := by
    apply ext
    intro u hu
    apply (Full.lex.lexAt (Full.mem hu) P.width.on P.step P.pencil).inj (x.mem u) (y.mem u)
    · rw [← smul_add_at _ P.fst, ← smul_add_at _ P.fst, hs]
    · rw [← smul_add_at _ P.snd, ← smul_add_at _ P.snd, ht]
  solve {x y} he := by
    have pointwise : ∀ u : HMat ℕ, ∃ e,
        (e ∈ (F.obj u).full ∧ (¬ u.Width F.supp → e = 0)) ∧
        (u.Width F.supp → F.map u (u+d) s.val e = x (u+d) ∧
          F.map u (u+d) t.val e = y (u+d)) := by
      intro u
      by_cases hu : u.Width F.supp
      · obtain ⟨e,h₁,h₂⟩ := (Full.lex.lexAt (Full.mem hu) P.width.on P.step P.pencil).lift
          (x.mem _) (y.mem _) (by rw [← smul_add_at _ P.snd, ← smul_add_at _ P.fst, he])
        exact ⟨e,⟨h₁,fun h => (h hu).elim⟩,fun _ => h₂⟩
      · exact ⟨0,⟨Cut.zero_mem _,fun _ => rfl⟩,fun h => (hu h).elim⟩
    choose f hf hg using pointwise
    refine ⟨⟨f,hf⟩,ext_add P.width ?_,ext_add P.width ?_⟩
    · intro u hu
      rw [smul_add_at _ P.fst]
      exact (hg u hu).1.symm
    · intro u hu
      rw [smul_add_at _ P.snd]
      exact (hg u hu).2.symm

variable (F) in
def grading : Grading T F.supp (Total F) where
  pr := pr
  idem u x := project_eq u (project_apply u x)
  shift := project_smul
  reg := reg
  add {p q r} hp hq he x := by
    apply ext_add r.width
    intro u hu
    have hv := hu.add r.width
    have mp : p.val ∈ T.H (u+r.deg-u) := by rw [add_sub_cancel_left, ← hp]; exact p.mem
    have mq : q.val ∈ T.H (u+r.deg-u) := by rw [add_sub_cancel_left, ← hq]; exact q.mem
    rwₒ [add_apply, smul_add_at _ rfl, smul_add_at _ hp, smul_add_at _ hq, he,
      Full.lex.map_add (Full.mem hu) (Full.mem hv) mp mq, Arr.add_apply]

/-- Surjectivity in a grade is epimorphicity of the row there. -/
theorem epi_iff (P : Pair d s t) (hu : u.Width F.supp) :
    (F.row u d s.val t.val).Epi ↔
    ∀ x, (grading F).Here (u+d+d) x → Hit s t x := by
  rw [row_epi_iff]
  have hv := hu.add P.width
  have hw := hv.add P.width
  constructor
  · intro h x hx
    obtain ⟨e,he,f,hf,eq⟩ := h _ (x.mem _)
    let a := single hv he
    let b := single hv hf
    have point : x (u+d+d) = (s • a + t • b) (u+d+d) := by
      unfold a b
      rw [add_apply, smul_add_at _ P.fst, smul_add_at _ P.snd, single_apply, single_apply, eq]
    have proj : x = (grading F).pr (u+d+d) (s • a + t • b) :=
      hx.symm.trans (project_eq _ point)
    rw [map_add, (grading F).shift' _ P.fst, (grading F).shift' _ P.snd] at proj
    exact ⟨_,_,proj⟩
  · intro h e he
    obtain ⟨a,b,eq⟩ := h (single hw he) (project_single hw he)
    refine ⟨_,a.mem _,_,b.mem _,?_⟩
    rw [← smul_add_at _ P.fst, ← smul_add_at _ P.snd, ← add_apply, ← eq, single_apply]

variable {B : Set (HMat ℕ)}

theorem axes (h : (F.over B).RawEx) : (grading F).Axes B := by
  intro i hi
  obtain ⟨q,s,t,hq,p,ex⟩ := h.exists_ex hi
  have hd : (q • diagId {i}).Width F.supp :=
    ((Width.diagId _).mono (Finset.singleton_subset_iff.mpr hi)).rat_smul _
  have P := pair hd.on ((Step.axis i).rat_smul hq.le) p
  exact ⟨q,_,_,hq,P,⟨hd,P.step.nonneg,fun hu => h.step hu hi hq.le⟩,
    fun u hu => (epi_iff P (h.width hu)).mp (ex u hu).epi⟩

theorem ex_hull [Steps] (h : (F.over B).RawEx) :
    (F.over (hull F.supp B)).Ex where
  toLex := Full.lex.over (fun _ hu => Full.mem hu.1) h.toGrid.hull
  epi hu hon hs p := by
    have P := pair (S := F.supp) hon hs p
    exact (epi_iff P hu.1).mpr (fun _ => (grading F).surj h.toGrid (axes h) P hu)

end Total

/-- Lex extension gives Ex extension over the upper hull. -/
theorem extension_ex [T.Laws] [Steps] (hf : F.RawEx)
    {G : Pen T C} (hs : G.supp = F.supp) (hd : G.dom = all F.supp)
    (e : G.EqOn F F.dom) (hg : G.Lex) :
    (G.over (hull F.supp F.dom)).Ex := by
  have : Full G := ⟨hg,by rw [hd, hs]; exact fun hu => hu⟩
  rw [← hs]
  apply Total.ex_hull
  exact ((G.eqOn_over _).trans e).rawEx_congr hf hs rfl

end OAI.NumberTheory.BSD.RADCOM.Pen.Proof
