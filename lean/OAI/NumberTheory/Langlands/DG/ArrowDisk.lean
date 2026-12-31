module

public import OAI.NumberTheory.Langlands.DG.ArrowDiag
public import OAI.NumberTheory.Langlands.DG.Chain.DiskLift

/-! # Arrow endpoint disk lifting -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

open Diag

variable {A B : Ch} {n : ℤ}

theorem Chain.diskLift_ker (f : Chain A B)
    (surj : ∀ y, Deg n y → ∃ x, Deg n x ∧ f x = y)
    (k : ∀ x, Deg (n+1) x → A.d x = 0 → f x = 0 → ∃ a, Deg n a ∧ A.d a = x ∧ f a = 0) :
    f.DiskLift n := by
  intro x y hx dx hy fxy
  obtain ⟨b,hb,rfl⟩ := surj y hy
  obtain ⟨a,ha,e,z⟩ := k (x - A.d b) (hx.sub hb.d) (by rw [map_sub,dx,A.dd,sub_self])
    (by rw [map_sub,fxy,f.d,sub_self])
  exact ⟨a+b,ha.add hb,by rw [map_add,e,sub_add_cancel],by rw [map_add,z,zero_add]⟩

namespace arrow.ConeFacts

theorem primitive (h : Subsingleton (A.H (n+1))) (x : A) (hx : Deg (n+1) x)
    (dx : A.d x = 0) : ∃ z, Deg n z ∧ A.d z = x := by
  obtain ⟨z,hz,dz⟩ : (⟨x,hx,dx⟩ : A.cycles (n+1)) - 0 ∈ A.boundaries (n+1) :=
    (Submodule.Quotient.eq _).mp (h.elim _ _)
  exact ⟨z,by simpa using hz,by simpa using dz⟩

variable {D : DGCat} {X Y W : D.Obj} {f : D.Z X Y} (c : D.Cone f)

/-! Maps into a cone. -/

variable (t : ℤ)

def put (a : D.hom W X) (b : D.hom W Y) : D.hom W c.obj :=
  D.comp c.i.1 b + sign t • D.comp c.j a

theorem put_deg {a : D.hom W X} {b : D.hom W Y} (ha : Deg t a) (hb : Deg (t-1) b) :
    Deg (t-1) (put c t a b) :=
  (show Deg (t-1) (D.comp c.i.1 b) from by simpa using D.comp_deg c.i.2.1 hb).add (by
    have h := D.comp_deg c.j_deg ha
    rw [show -1 + t = t - 1 by omega] at h
    exact h.smul _)

theorem put_d (a : D.hom W X) (b : D.hom W Y) :
    (D.hom _ _).d (put c t a b) =
    put c (t+1) ((D.hom _ _).d a) ((D.hom _ _).d b + sign t • D.comp f.1 a) := by
  rw [put,put,map_add,map_smul,D.d_comp _ c.i.2.1,D.d_comp _ c.j_deg,
    c.i.2.2,c.d_j,D.assoc]
  simp [sign_add,smul_add,add_assoc]

theorem put_p (a : D.hom W X) (b : D.hom W Y) :
    D.comp c.p (put c t a b) = b := by simp [put, ← D.assoc, c.pi, c.pj]

theorem put_q (a : D.hom W X) (b : D.hom W Y) :
    sign t • D.comp c.q (put c t a b) = a := by simp [put, ← D.assoc, c.qi, c.qj, smul_smul]


theorem put_split {z : D.hom W c.obj} (hz : Deg (t-1) z) :
    ∃ a b, Deg t a ∧ Deg (t-1) b ∧ put c t a b = z := by
  refine ⟨sign t • D.comp c.q z,D.comp c.p z, Deg.smul ?_ _,?_,?_⟩
  · have h := D.comp_deg c.q_deg hz
    rwa [show 1+(t-1) = t by omega] at h
  · simpa using D.comp_deg c.p_deg hz
  · simp only [put,map_smul,← D.assoc,smul_smul]
    simp
    rw [← LinearMap.add_apply,← map_add,c.total,D.id_comp]

theorem put_primitive (h : Subsingleton ((D.hom W c.obj).H n))
    {a : D.hom W X} {b : D.hom W Y} (ha : Deg (n+1) a) (hb : Deg (n+1-1) b)
    (da : (D.hom _ _).d a = 0) (db : (D.hom _ _).d b + sign (n+1) • D.comp f.1 a = 0) :
    ∃ x y, Deg n x ∧ Deg (n-1) y ∧ (D.hom _ _).d x = a ∧
      (D.hom _ _).d y + sign n • D.comp f.1 x = b := by
  obtain ⟨z,hz,e⟩ := primitive (n := n-1) (by simpa using h) (put c (n+1) a b)
    (by simpa using put_deg c _ ha hb) (by rw [put_d,da,db]; simp [put])
  obtain ⟨x,y,hx,hy,rfl⟩ := put_split c _ hz
  rw [put_d] at e
  exact ⟨x,y,hx,hy,by rw [← put_q c _ a b, ← e, put_q], by rw [← put_p c _ a b, ← e, put_p]⟩


/-! Maps out of a cone. -/

theorem out_zero {z : D.hom c.obj W}
    (i : D.comp z c.i.1 = 0) (j : D.comp z c.j = 0) : z = 0 := by
  rw [← D.comp_id z, ← c.total,map_add, ← D.assoc,i, ← D.assoc,j]
  simp

theorem out_make {a : D.hom Y W} {b : D.hom X W} (ha : Deg t a) (hb : Deg (t-1) b) :
    ∃ z, Deg t z ∧ D.comp z c.i.1 = a ∧ D.comp z c.j = b := by
  refine ⟨D.comp a c.p + D.comp b c.q, Deg.add ?_ ?_, ?_, ?_⟩
  · simpa using D.comp_deg ha c.p_deg
  · simpa using D.comp_deg hb c.q_deg
  · simp [D.assoc,c.pi,c.qi]
  · simp [D.assoc,c.pj,c.qj]

theorem out_d {z : D.hom c.obj W} (hz : Deg t z) :
    D.comp ((D.hom _ _).d z) c.i.1 = (D.hom _ _).d (D.comp z c.i.1) ∧
    D.comp ((D.hom _ _).d z) c.j =
      (D.hom _ _).d (D.comp z c.j) - sign t • D.comp (D.comp z c.i.1) f.1 := by
  rw [D.d_comp _ hz, D.d_comp _ hz,c.i.2.2,c.d_j,D.assoc]
  simp

theorem out_primitive (h : Subsingleton ((D.hom c.obj W).H (n+1)))
    {a : D.hom Y W} {b : D.hom X W} (ha : Deg (n+1) a) (hb : Deg (n+1-1) b)

    (da : (D.hom _ _).d a = 0) (db : (D.hom _ _).d b - sign (n+1) • D.comp a f.1 = 0) :
    ∃ x y, Deg n x ∧ Deg (n-1) y ∧ (D.hom _ _).d x = a ∧
      (D.hom _ _).d y - sign n • D.comp x f.1 = b := by
  obtain ⟨z,hz,rfl,rfl⟩ := out_make c _ ha hb
  obtain ⟨w,hw,rfl⟩ := primitive h z hz (out_zero c
    ((out_d c _ hz).1.trans da) ((out_d c _ hz).2.trans db))
  exact ⟨_,_,by simpa using D.comp_deg hw c.i.2.1,D.comp_deg hw c.j_deg,
    (out_d c _ hw).1.symm,(out_d c _ hw).2.symm⟩

end arrow.ConeFacts

namespace arrow

open ConeFacts

variable {D : DGCat} {u v : Diag arrow D}

theorem hom_make
    {a : D.hom (u.ob false) (v.ob false)} {b : D.hom (u.ob true) (v.ob true)}
    {e : D.hom (u.ob false) (v.ob true)} (ha : Deg n a) (hb : Deg n b) (he : Deg (n-1) e) :
    ∃ x : (arrow ⤇ D).hom u v, Deg n x ∧
      (vert D false).map x = a ∧ (vert D true).map x = b ∧ eval x gen = e := by
  obtain ⟨x,hx,h,w⟩ := arrowGraph.exists_hom (f := u) (g := v) n (pair a b)
    (by rintro _ _ ⟨⟩; exact e) (by rintro (_|_); exact ha; exact hb)
    (by rintro _ _ ⟨⟩; exact he)
  exact ⟨x,hx,h false,h true,w .gen⟩


theorem hom_eq {x y : (arrow ⤇ D).hom u v}
    (a : (vert D false).map x = (vert D false).map y)
    (b : (vert D true).map x = (vert D true).map y)
    (e : eval x gen = eval y gen) : x = y :=
  arrowGraph.hom_ext (by rintro (_|_); exact a; exact b) (by rintro _ _ ⟨⟩; exact e)

/-- Disk lifting for evaluation at target. -/
theorem disk_target (c : D.Cone v.arrZ) (h : Subsingleton ((D.hom (u.ob false) c.obj).H n)) :
    (@(vert D true).map u v).DiskLift n := by
  apply Chain.diskLift_ker
  · intro y hy
    obtain ⟨x,hx,_,w,_⟩ := hom_make (u := u) (v := v) (Deg.zero ..) hy (Deg.zero ..)
    exact ⟨x,hx,w⟩
  intro x hx dx ex
  have hd := eval_d_arrow hx arrow_gen
  rw [dx,ex,map_zero,LinearMap.zero_apply,map_zero,LinearMap.zero_apply,smul_zero,sub_zero] at hd
  obtain ⟨a,b,ha,hb,da,db⟩ := put_primitive c h ((vert D false).map.deg hx)
    (deg_eval hx arrow_gen.deg) (by rw [Chain.d,dx,map_zero]) hd.symm
  obtain ⟨t,ht,ea,e,eb⟩ := hom_make (u := u) (v := v) ha (Deg.zero ..) hb
  refine ⟨t,ht,hom_eq ?_ ?_ ?_,e⟩
  · rw [← Chain.d,ea]
    exact da
  · rw [← Chain.d,e,map_zero,ex]
  · rw [eval_d_arrow ht arrow_gen,ea,e,eb,map_zero,LinearMap.zero_apply,smul_zero,sub_zero]
    exact db


/-- Disk lifting for evaluation at source. -/
theorem disk_source (c : D.Cone u.arrZ) (h : Subsingleton ((D.hom c.obj (v.ob true)).H (n+1))) :
    (@(vert D false).map u v).DiskLift n := by
  apply Chain.diskLift_ker
  · intro y hy
    obtain ⟨x,hx,w,_,_⟩ := hom_make (u := u) (v := v) hy (Deg.zero ..) (Deg.zero ..)
    exact ⟨x,hx,w⟩
  intro x hx dx ex
  have hd := eval_d_arrow hx arrow_gen
  rw [dx,ex,map_zero,LinearMap.zero_apply,map_zero,smul_zero,add_zero] at hd
  obtain ⟨a,b,ha,hb,da,db⟩ := out_primitive c h ((vert D true).map.deg hx)
    (deg_eval hx arrow_gen.deg) (by rw [Chain.d,dx,map_zero]) hd.symm
  obtain ⟨t,ht,e,ea,eb⟩ := hom_make (u := u) (v := v) (Deg.zero ..) ha hb
  refine ⟨t,ht,hom_eq ?_ ?_ ?_,e⟩
  · rw [← Chain.d,e,map_zero,ex]
  · rw [← Chain.d,ea]
    exact da
  · rw [eval_d_arrow ht arrow_gen,ea,e,eb,map_zero,smul_zero,add_zero]
    exact db

end arrow
end OAI.NumberTheory.Langlands.DG
