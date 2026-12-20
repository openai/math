module
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Bits
public import OAI.NumberTheory.RankCircuits.HPerm

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {E : Lab C}

abbrev room (Ω : NSA.Obj.{0}) [HFinite Ω] [Testable Ω] [Nonempty Ω] {V : C.Obj}
    (pos : 0 < V.dim) : Lab C where
  Ω := Ω
  V _ := V
  legal_V := by legal
  pos := by rwa [ravg_const]

variable {Ω : NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V : C.Obj} {pos : 0 < V.dim}

@[simp] theorem room_mass : (room Ω pos).mass = V.dim := ravg_const (I := Ω) V.dim

theorem room_mean (f : Ω → G.R) (l : Legal f) :
    (room Ω pos).mean f = ravg (fun w => f w / V.dim) := by
  rw [mean, room_mass]
  simp only [div_eq_inv_mul]; rw [ravg_mul _ l]

variable (g : HPerm Ω) {p : G.R}

theorem room_perm (pos : 0 < V.dim) (f : Ω → G.R) (l : Legal f := by legal) :
    (room Ω pos).mean (fun w => f (g w)) = (room Ω pos).mean f := by
  unfold mean; rw [ravg_reindex g (by legal) (HEquiv.equiv g).bijective l]

namespace Cut
variable (X Y : (room Ω pos).Cut)

def pull : (room Ω pos).Cut := ⟨fun w => X (g w), by legal⟩
@[legal] theorem legal_pull : Legal (pull (Ω := Ω) (pos := pos)) := by unfold pull; legal
@[labEval] theorem pull_val (w) : X.pull g w = X (g w) := rfl

@[simp] theorem pull_self : X.pull 1 = X := by
  pilot (room Ω pos); intro w; rw [HPerm.one_apply]

theorem pull_mul (h) : X.pull (g * h) = (X.pull g).pull h := by
  pilot (room Ω pos); intro w; rw [HPerm.mul_apply]

@[simp] theorem pull_dim : (X.pull g).dim = X.dim :=
  room_perm g pos (fun w => (X w).dim)

@[simp] theorem pull_leak : (X.pull g).leak (Y.pull g) = X.leak Y :=
  room_perm g pos (fun w => (X w).leak (Y w))

end Cut

namespace Ray
variable (X Y : (room Ω pos).Ray)

def pull : (room Ω pos).Ray := ⟨fun w => X (g w), by legal⟩
@[legal] theorem legal_pull : Legal (pull (Ω := Ω) (pos := pos)) := by unfold pull; legal
@[labEval] theorem pull_val (w) : X.pull g w = X (g w) := rfl

@[simp] theorem pull_self : X.pull 1 = X := by
  pilot (room Ω pos); intro w; rw [HPerm.one_apply]

theorem pull_mul (h) : X.pull (g * h) = (X.pull g).pull h := by
  pilot (room Ω pos); intro w; rw [HPerm.mul_apply]

@[simp] theorem pull_d2 : (X.pull g).d2 (Y.pull g) = X.d2 Y :=
  room_perm g pos (fun w => (X w).d (Y w)^2)

@[simp] theorem pull_pair : (X.pull g).pair (Y.pull g) = X.pair Y :=
  room_perm g pos (fun w => (X w).pair (Y w))

@[simp] theorem pull_energy : (X.pull g).energy = X.energy :=
  room_perm g pos (fun w => (X w).pair (X w))

@[simp] theorem pull_tr : (X.pull g).tr = X.tr :=
  room_perm g pos (fun w => (X w).tr)

end Ray

namespace Ray
variable (X Y : (room Ω pos).Ray)

@[simp] theorem cut_pull (t) : (X.pull g).cut t = (X.cut t).pull g := rfl

@[simp] theorem zero_pull : (0 : (room Ω pos).Ray).pull g = 0 := rfl

@[simp] theorem bend_pull (f) : (X.bend f).pull g = (X.pull g).bend f := rfl

@[simp] theorem add_pull : (X + Y).pull g = X.pull g + Y.pull g := rfl

variable {X Y}

theorem Whole.pull (h : X.Whole p) : (X.pull g).Whole p := by
  obtain ⟨r,n,m,x⟩ := h
  exact ⟨r,n,m,fun w => x (g w)⟩

theorem Near.pull (h : X ≈ᵣ[p] Y) : X.pull g ≈ᵣ[p] Y.pull g := by rwa [Near,pull_d2]

end Ray
end OAI.NumberTheory.RankCircuits.XTR.Lab
