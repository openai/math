module
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Ops
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Descend

/-!
# Laws on subsystems and quotients
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.WallRep
open Sheet Sheet.Arr Sheet.Ob

variable {J : Type} {C : Sheet}
  {W W' W'' : WallRep C J} {D D' : WallDom}
  {A B : HMat ℕ} {p q : Wall J} {f g : HMat ℕ → C.Arr}
  {T : Tower} {P P' : HMat ℕ → Prop} {m m' m'' : MarkMap T C}

variable {U V : HMat ℕ → C.Cut}

theorem Subsys.into (h : W.Subsys D U) (dc : D.Closed) (hA : D.Valid A) (hp : D.Step p) :
    (W.into p A).map (U (A - p.wt)) ≤ U A := by
  simpa only [WallRep.into, sub_add_cancel] using h.stable (dc.back hA hp) hp

theorem Hom.im_subsys (h : W.Hom D W' f) :
    W'.Subsys D (fun A => (f A).im) where
  le hA := (h.on hA).tgt ▸ im_le_full _
  stable hA hp := by rw [← im_comp, ← h.comm hA hp]; exact im_comp_le_im ..

theorem Hom.ker_subsys (h : W.Hom D W' f) (dc : D.Closed) (t : W.Typed D) :
    W.Subsys D (fun A => (f A).ker) where
  le hA := (h.on hA).src ▸ ker_le_full _
  stable hA hp := by
    have a := h.on hA
    have b := h.on (dc.step hA hp)
    have d := t.on hA hp
    rwₒ [map_le_iff_le_comap, ← ker_comp, h.comm hA hp]
    exact ker_le_ker_comp ..

theorem intertwine_im (h : m.Intertwine D P m' f) :
    m'.Stable D P (fun A => (f A).im) := by
  intro A H x hA hH hx
  rw [← im_comp, ← h hA hH hx]
  exact im_comp_le_im ..

theorem intertwine_ker (h : W.Hom D W' f) (i : m.Intertwine D P m' f)
    (pc : D.MarkClosed P) (t : W.MarkTyped D P m) :
    m.Stable D P (fun A => (f A).ker) := by
  intro A H x hA hH hx
  have a := h.on hA
  have b := h.on (pc.valid hA hH)
  have d := t.on hA hH hx
  rwₒ [map_le_iff_le_comap, ← ker_comp, i hA hH hx]
  exact ker_le_ker_comp ..

theorem Laws.im_subsys (h : W.Laws D) (dc : D.Closed) (hp : D.Step p) :
    W.Subsys D (W.im p) :=
  ⟨fun hA => h.im_le dc hA hp, fun hA hq => h.map_im_le dc hA hp hq⟩

theorem MarkLaws.stable_im (h : W.MarkLaws D P m) (dc : D.Closed) (hp : D.Step p) :
    m.Stable D P (W.im p) := by
  intro A H x hA hH hx
  have := h.comm (dc.back hA hp) hH hx hp
  rw [sub_add_cancel, sub_add_eq_add_sub] at this
  rw [im, into, ← im_comp, this]
  exact im_comp_le_im ..

section

variable [C.Reg]

section
variable (W) (U)

@[simp] theorem sub_X (A : HMat ℕ) :
    (W.sub U).X A = (W.X A).sub (U A) := rfl

@[simp] theorem sub_d (p : Wall J) (A : HMat ℕ) :
    (W.sub U).d p A = (W.d p A).subMap (U A) (U (A + p.wt)) := rfl

@[simp] theorem sub_into (p : Wall J) (A : HMat ℕ) :
    (W.sub U).into p A = (W.into p A).subMap (U (A - p.wt)) (U A) := by
  rw [into, into, sub_d, sub_add_cancel]

/-- The componentwise inclusion. -/
abbrev incl (A : HMat ℕ) : C.Arr := (W.X A).incl (U A)

end

theorem Typed.sub (t : W.Typed D) (U : HMat ℕ → C.Cut) : (W.sub U).Typed D where
  on hA hp := (t.on hA hp).subMap _ _

theorem MarkTyped.sub (t : W.MarkTyped D P m) (U : HMat ℕ → C.Cut) :
    (W.sub U).MarkTyped D P (m.sub U) where
  on hA hH hx := (t.on hA hH hx).subMap _ _

theorem Subsys.incl (h : W.Subsys D U) (t : W.Typed D) :
    (W.sub U).Hom D W (W.incl U) where
  on _ := by simp [WallRep.incl]
  comm hA hp := (t.on hA hp).incl_subMap (h.stable hA hp)

theorem MarkTyped.incl (t : W.MarkTyped D P m) (h : m.Stable D P U) :
    (m.sub U).Intertwine D P m (W.incl U) := by
  intro A H x hA hH hx
  exact (t.on hA hH hx).incl_subMap (h hA hH hx)

theorem Laws.sub (l : W.Laws D) (dc : D.Closed) (h : W.Subsys D U) :
    (W.sub U).Laws D :=
  (h.incl l.typed).laws_mono (fun _ _ => Ob.mono_incl ..) dc (l.typed.sub _) l

theorem MarkLaws.subsys [T.BasicLaws] (l : W.MarkLaws D P m)
    (dc : D.Closed) (pc : D.MarkClosed P)
    (t : W.Typed D) (h : W.Subsys D U) (hm : m.Stable D P U) :
    (W.sub U).MarkLaws D P (m.sub U) :=
  (h.incl t).markLaws_mono (fun _ _ => Ob.mono_incl ..)
    (l.typed.incl hm) dc pc (t.sub _) (l.typed.sub _) l

theorem MarkLinear.sub [T.BasicLaws] [C.Linear KB] (l : W.MarkLinear D m)
    (h0 : P 0) (t : W.Typed D) (u : W.MarkTyped D P m)
    (h : W.Subsys D U) (hm : m.Stable D P U) :
    (W.sub U).MarkLinear D (m.sub U) :=
  (h.incl t).markLinear_mono (fun _ _ => Ob.mono_incl ..)
    (u.incl hm) h0 (u.sub _) l

end

section

variable [C.Coker]

section
variable (W) (U)

@[simp] theorem quot_X (A : HMat ℕ) :
    (W.quot U).X A = (W.X A).quot (U A) := rfl

@[simp] theorem quot_d (p : Wall J) (A : HMat ℕ) :
    (W.quot U).d p A = (W.d p A).quotMap (U A) (U (A + p.wt)) := rfl

@[simp] theorem quot_into (p : Wall J) (A : HMat ℕ) :
    (W.quot U).into p A = (W.into p A).quotMap (U (A - p.wt)) (U A) := by
  rw [into, into, quot_d, sub_add_cancel]

/-- The componentwise projection. -/
abbrev proj (A : HMat ℕ) : C.Arr := (W.X A).proj (U A)

end

theorem Typed.quot (t : W.Typed D) (U : HMat ℕ → C.Cut) : (W.quot U).Typed D where
  on hA hp := (t.on hA hp).quotMap _ _

theorem MarkTyped.quot (t : W.MarkTyped D P m) (U : HMat ℕ → C.Cut) :
    (W.quot U).MarkTyped D P (m.quot U) where
  on hA hH hx := (t.on hA hH hx).quotMap _ _

theorem Subsys.proj (h : W.Subsys D U) (t : W.Typed D) :
    W.Hom D (W.quot U) (W.proj U) where
  on _ := by simp [WallRep.proj]
  comm hA hp := ((t.on hA hp).quotMap_proj (h.stable hA hp)).symm

theorem MarkTyped.proj (t : W.MarkTyped D P m) (h : m.Stable D P U) :
    m.Intertwine D P (m.quot U) (W.proj U) := by
  intro A H x hA hH hx
  exact ((t.on hA hH hx).quotMap_proj (h hA hH hx)).symm

theorem Laws.quot (l : W.Laws D) (dc : D.Closed) (h : W.Subsys D U) :
    (W.quot U).Laws D :=
  (h.proj l.typed).laws_epi (fun _ _ => Ob.epi_proj ..) dc (l.typed.quot _) l

theorem MarkLaws.quot [T.BasicLaws] (l : W.MarkLaws D P m)
    (dc : D.Closed) (pc : D.MarkClosed P)
    (t : W.Typed D) (h : W.Subsys D U) (hm : m.Stable D P U) :
    (W.quot U).MarkLaws D P (m.quot U) :=
  (h.proj t).markLaws_epi (fun _ _ => Ob.epi_proj ..)
    (l.typed.proj hm) dc pc (t.quot _) (l.typed.quot _) l

theorem MarkLinear.quot [T.BasicLaws] [C.Linear KB] (l : W.MarkLinear D m)
    (h0 : P 0) (t : W.Typed D) (u : W.MarkTyped D P m)
    (h : W.Subsys D U) (hm : m.Stable D P U) :
    (W.quot U).MarkLinear D (m.quot U) :=
  (h.proj t).markLinear_epi (fun _ _ => Ob.epi_proj ..)
    (u.proj hm) h0 (u.quot _) l

end

variable [C.Coker]

theorem Cover.quot (c : W.Cover D) (dc : D.Closed) (t : W.Typed D) (h : W.Subsys D U) :
    (W.quot U).Cover D :=
  (h.proj t).cover (fun _ _ => Ob.epi_proj ..) dc (t.quot _) c

theorem MarkCover.quot (c : W.MarkCover D P m) (pc : D.MarkClosed P)
    (t : W.Typed D) (u : W.MarkTyped D P m)
    (h : W.Subsys D U) (hm : m.Stable D P U) :
    (W.quot U).MarkCover D P (m.quot U) :=
  (h.proj t).markCover (fun _ _ => Ob.epi_proj ..) (u.proj hm) pc (u.quot _) c

end OAI.NumberTheory.BSD.RADCOM.WallRep
