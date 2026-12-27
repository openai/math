module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.Reaching

/-!
# Splitting the overlap
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate BSD.Common BSD.Common.Sch CategoryTheory Filter Topology

namespace BSD.P6.PathMark.Fabric

variable {X Z : QP ℚ} {F G H : Fabric X}
  {q : X ⟶ Z} {ℓ : X ⟶ Plane} {j : X ⟶ X}
  {c : Z.space.AffChart} {x : X.space.All}

namespace View

variable {a : X.space.All → ℂ} {i k : Bool}
  (v : View q ℓ a c i) (w : View q ℓ a c k)

private theorem divide (h : v.Reaching F) (y : F.Sect v.d) :
    ∃ m y', F.localizeAt v.maps m + v.t • y' = y := by
  obtain ⟨_,r⟩ := h.reach y
  cases r with
  | void => exact ⟨0,0,by simp⟩
  | step => exact ⟨_,_,rfl⟩

private theorem split_pole (e : i ≠ k) (h : v.Reaching F)
    (y : F.Sect v.d) (n : ℕ) :
    ∃ (s : F.Sect v.d) (t : F.Sect w.d), ∀ x ∈ v.d.region ∩ w.d.region,
      s.val x - t.val x = (w.d.value w.t x)^n • y.val x := by
  induction n generalizing y with
  | zero => exact ⟨y,0,by simp⟩
  | succ n ih =>
    obtain ⟨m,y',rfl⟩ := v.divide h y
    obtain ⟨s,t,r⟩ := ih y'
    refine ⟨s,t - w.t^(n+1) • F.localizeAt w.maps m,?_⟩
    intro x hx
    simp only [Sect.val_sub,Sect.val_add,Sect.val_smul,Pi.sub_apply,Pi.add_apply,
      Pi.smul_apply',w.d.value_pow hx.2,val_local _ _ hx.1,val_local _ _ hx.2]
    rw [sub_sub_eq_add_sub, add_sub_right_comm, r x hx, smul_add, ←mul_smul,pow_succ,
      mul_assoc,w.mutual_t v e.symm hx.2 hx.1,mul_one,add_comm]

/-- Every section on the overlap is a difference. -/
theorem split_seam (e : i ≠ k) (h : v.Reaching F) (l : F.Co)
    {r} (hr : F.On (v.d.region ∩ w.d.region) r) :
    ∃ (s : F.Sect v.d) (t : F.Sect w.d), ∀ x ∈ v.d.region ∩ w.d.region,
      s.val x - t.val x = r x := by
  obtain ⟨n,u⟩ := (l.extend v.d.isOpen_region (fun _ hx ↦ v.d.algAt hx v.t)
    (fun _ hx ne ↦ hr ⟨hx,(v.ne_t_iff w e hx).mp ne⟩)).exists
  obtain ⟨s,t,m⟩ := v.split_pole w e h (cut v.d u) n
  exact ⟨s,t,fun x hx ↦ by
    rw [m x hx,cut_val _ hx.1,Pi.smul_apply',Pi.pow_apply,←mul_smul,←mul_pow,
      w.mutual_t v e.symm hx.2 hx.1,one_pow,one_smul]⟩

variable {f : F ⟶ G} {g : G ⟶ H}

include w in
/-- Vanishing on the kernel term makes lifting possible. -/
theorem lift_relative (e : i ≠ k) (h : v.Reaching F)
    (l : G.Co) (b : Short f g) :
    Function.Surjective ((g.push q).sect c) := by
  intro z
  obtain ⟨y,p⟩ := (b.sect l.quasi _).surj (H.localizeAt v.maps z)
  obtain ⟨y',p'⟩ := (b.sect l.quasi _).surj (H.localizeAt w.maps z)
  have u : G.On (v.d.region ∩ w.d.region) (y.val-y'.val) :=
    fun _ hx ↦ G.sub (y.valid hx.1) (y'.valid hx.2)
  have zz x (hx : x ∈ v.d.region ∩ w.d.region) : g.act (y.val-y'.val) x = 0 := by
    rw [map_sub,Pi.sub_apply,←val_sect,←val_sect,p,p',val_local _ _ hx.1,
      val_local _ _ hx.2,sub_self]
  obtain ⟨r,hr,n⟩ := b.lift_on (v.d.isOpen_region.inter w.d.isOpen_region) u zz
  obtain ⟨s,t,j⟩ := v.split_seam w e h (b.co l) hr
  have match' x (hx : x ∈ v.d.region ∩ w.d.region) :
      (y - f.sect _ s).val x = (y' - f.sect _ t).val x := by
    rw [Sect.val_sub,Sect.val_sub,Pi.sub_apply,Pi.sub_apply,
      val_sect,val_sect,sub_eq_sub_iff_sub_eq_sub, ←Pi.sub_apply, ←n x hx]
    simp only [act_apply,←map_sub,j x hx]
  obtain ⟨m,i,i'⟩ := glue_local v.maps w.maps (v.cover w e) _ _ match'
  have kill {d} (s : F.Sect d) := (b.exact_sect d _).mpr ⟨s,rfl⟩
  refine ⟨m, ext_local v.maps w.maps (v.cover w e) ?_ ?_⟩
  · rw [local_sect,i,map_sub,kill,sub_zero,p]
  · rw [local_sect,i',map_sub,kill,sub_zero,p']

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.View
