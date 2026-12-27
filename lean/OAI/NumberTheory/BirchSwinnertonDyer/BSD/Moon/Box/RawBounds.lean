module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Sub
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Ops

/-!
# Bounds on boxes, before passage to cohomology
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open Plate CategoryTheory

variable {X Y : Land} {A B C : Box X} {i j k : ℤ} {u : A.raw B} {v : B.raw C}

theorem RawGE.vanishes (h : A.RawGE i) (e : j < i) : A.RawVanishes j :=
  fun x ↦ h x e
theorem RawLE.vanishes (h : A.RawLE i) (e : i < j) : A.RawVanishes j :=
  fun x ↦ h x e
theorem RawSingle.vanishes (h : A.RawSingle i) (e : j ≠ i) : A.RawVanishes j :=
  fun x ↦ (h x).vanishes e

theorem rawSingle_iff : A.RawSingle i ↔ A.RawGE i ∧ A.RawLE i :=
  ⟨fun h ↦ ⟨h.ge,h.le⟩, fun h x ↦ DG.single_iff.mpr ⟨h.1 x,h.2 x⟩⟩

theorem RawGE.mono (h : A.RawGE i) (e : j ≤ i) : A.RawGE j :=
  fun x ↦ (h x).mono e
theorem RawLE.mono (h : A.RawLE i) (e : i ≤ j) : A.RawLE j :=
  fun x ↦ (h x).mono e

theorem RawVanishes.pull (h : A.RawVanishes i) (f : Y ⟶ X) : (pull f A).RawVanishes i :=
  fun y ↦ h (f y)
theorem RawGE.pull (h : A.RawGE i) (f : Y ⟶ X) : (pull f A).RawGE i :=
  fun y ↦ h (f y)
theorem RawLE.pull (h : A.RawLE i) (f : Y ⟶ X) : (pull f A).RawLE i :=
  fun y ↦ h (f y)
theorem RawSingle.pull (h : A.RawSingle i) (f : Y ⟶ X) : (pull f A).RawSingle i :=
  fun y ↦ h (f y)
theorem RawZeroD.pull (h : A.RawZeroD) (f : Y ⟶ X) : (pull f A).RawZeroD :=
  fun y ↦ h (f y)

namespace RawMap

theorem Monic.vanishes (s : u.Monic) (du : (A.raw B).Deg i u)
    (b : B.RawVanishes (k+i)) : A.RawVanishes k :=
  fun x _ d ↦ s x (by rw [map_zero]; exact b x (raw.deg_iff'.mp du x d))

theorem Epic.vanishes (s : u.Epic) (du : (A.raw B).Deg i u)
    (a : A.RawVanishes (k-i)) : B.RawVanishes k := by
  intro x _ d
  obtain ⟨y,dy,rfl⟩ := s.lift_deg du x d
  rw [a x dy,map_zero]

theorem Exact.vanishes (s : u.Exact v) (du : (A.raw B).Deg i u) (dv : (B.raw C).Deg j v)
    (a : A.RawVanishes (k-i)) (c : C.RawVanishes (k+j)) : B.RawVanishes k := by
  intro x _ d
  obtain ⟨y,rfl⟩ := (s x _).mp (c x (raw.deg_iff'.mp dv x d))
  rw [← d.eq,(raw.deg_iff'.mp du x).part,(a x).part,map_zero]

theorem Monic.vanishes₀ (s : u.Monic) (du : (A.raw B).Deg 0 u)
    (b : B.RawVanishes k) : A.RawVanishes k :=
  s.vanishes du (by simpa using b)

theorem Epic.vanishes₀ (s : u.Epic) (du : (A.raw B).Deg 0 u)
    (a : A.RawVanishes k) : B.RawVanishes k :=
  s.vanishes du (by simpa using a)

theorem Exact.vanishes₀ (s : u.Exact v) (du : (A.raw B).Deg 0 u) (dv : (B.raw C).Deg 0 v)
    (a : A.RawVanishes k) (c : C.RawVanishes k) : B.RawVanishes k :=
  s.vanishes du dv (by simpa using a) (by simpa using c)

theorem SES.vanishes (s : u.SES v) (a : A.RawVanishes k) (c : C.RawVanishes k) :
    B.RawVanishes k :=
  s.exact.vanishes₀ s.left.deg s.right.deg a c

theorem Monic.ge (s : u.Monic) (du : (A.raw B).Deg i u)
    (b : B.RawGE (k+i)) : A.RawGE k :=
  rawGE_iff.mpr fun _ _ ↦
    s.vanishes du (b.vanishes (by omega))

theorem Monic.ge₀ (s : u.Monic) (du : (A.raw B).Deg 0 u)
    (b : B.RawGE k) : A.RawGE k :=
  s.ge du (by simpa using b)

theorem Epic.ge (s : u.Epic) (du : (A.raw B).Deg i u)
    (a : A.RawGE (k-i)) : B.RawGE k :=
  rawGE_iff.mpr fun _ _ ↦
    s.vanishes du (a.vanishes (by omega))

theorem Epic.ge₀ (s : u.Epic) (du : (A.raw B).Deg 0 u)
    (a : A.RawGE k) : B.RawGE k :=
  s.ge du (by simpa using a)

theorem Exact.ge (s : u.Exact v) (du : (A.raw B).Deg i u) (dv : (B.raw C).Deg j v)
    (a : A.RawGE (k-i)) (c : C.RawGE (k+j)) : B.RawGE k :=
  rawGE_iff.mpr fun _ _ ↦
    s.vanishes du dv (a.vanishes (by omega)) (c.vanishes (by omega))

theorem Exact.ge₀ (s : u.Exact v) (du : (A.raw B).Deg 0 u) (dv : (B.raw C).Deg 0 v)
    (a : A.RawGE k) (c : C.RawGE k) : B.RawGE k :=
  s.ge du dv (by simpa using a) (by simpa using c)

theorem SES.ge (s : u.SES v) (a : A.RawGE k) (c : C.RawGE k) :
    B.RawGE k :=
  s.exact.ge₀ s.left.deg s.right.deg a c

theorem Monic.le (s : u.Monic) (du : (A.raw B).Deg i u)
    (b : B.RawLE (k+i)) : A.RawLE k :=
  rawLE_iff.mpr fun _ _ ↦
    s.vanishes du (b.vanishes (by omega))

theorem Monic.le₀ (s : u.Monic) (du : (A.raw B).Deg 0 u)
    (b : B.RawLE k) : A.RawLE k :=
  s.le du (by simpa using b)

theorem Epic.le (s : u.Epic) (du : (A.raw B).Deg i u)
    (a : A.RawLE (k-i)) : B.RawLE k :=
  rawLE_iff.mpr fun _ _ ↦
    s.vanishes du (a.vanishes (by omega))

theorem Epic.le₀ (s : u.Epic) (du : (A.raw B).Deg 0 u)
    (a : A.RawLE k) : B.RawLE k :=
  s.le du (by simpa using a)

theorem Exact.le (s : u.Exact v) (du : (A.raw B).Deg i u) (dv : (B.raw C).Deg j v)
    (a : A.RawLE (k-i)) (c : C.RawLE (k+j)) : B.RawLE k :=
  rawLE_iff.mpr fun _ _ ↦
    s.vanishes du dv (a.vanishes (by omega)) (c.vanishes (by omega))

theorem Exact.le₀ (s : u.Exact v) (du : (A.raw B).Deg 0 u) (dv : (B.raw C).Deg 0 v)
    (a : A.RawLE k) (c : C.RawLE k) : B.RawLE k :=
  s.le du dv (by simpa using a) (by simpa using c)

theorem SES.le (s : u.SES v) (a : A.RawLE k) (c : C.RawLE k) :
    B.RawLE k :=
  s.exact.le₀ s.left.deg s.right.deg a c

theorem Monic.single (s : u.Monic) (du : (A.raw B).Deg i u)
    (b : B.RawSingle (k+i)) : A.RawSingle k :=
  rawSingle_iff.mpr ⟨s.ge du b.ge, s.le du b.le⟩

theorem Monic.single₀ (s : u.Monic) (du : (A.raw B).Deg 0 u)
    (b : B.RawSingle k) : A.RawSingle k :=
  s.single du (by simpa using b)

theorem Epic.single (s : u.Epic) (du : (A.raw B).Deg i u)
    (a : A.RawSingle (k-i)) : B.RawSingle k :=
  rawSingle_iff.mpr ⟨s.ge du a.ge, s.le du a.le⟩

theorem Epic.single₀ (s : u.Epic) (du : (A.raw B).Deg 0 u)
    (a : A.RawSingle k) : B.RawSingle k :=
  s.single du (by simpa using a)

theorem Exact.single (s : u.Exact v) (du : (A.raw B).Deg i u) (dv : (B.raw C).Deg j v)
    (a : A.RawSingle (k-i)) (c : C.RawSingle (k+j)) : B.RawSingle k :=
  rawSingle_iff.mpr ⟨s.ge du dv a.ge c.ge, s.le du dv a.le c.le⟩

theorem Exact.single₀ (s : u.Exact v) (du : (A.raw B).Deg 0 u) (dv : (B.raw C).Deg 0 v)
    (a : A.RawSingle k) (c : C.RawSingle k) : B.RawSingle k :=
  s.single du dv (by simpa using a) (by simpa using c)

theorem SES.single (s : u.SES v) (a : A.RawSingle k) (c : C.RawSingle k) :
    B.RawSingle k :=
  s.exact.single₀ s.left.deg s.right.deg a c

end RawMap

theorem RawVanishes.sub (h : A.RawVanishes i) (S : A.Sub) : S.sub.RawVanishes i :=
  S.monic_ι.vanishes₀ S.closed_ι.deg h

theorem RawVanishes.quot (h : A.RawVanishes i) (S : A.Sub) : S.quot.RawVanishes i :=
  S.epic_π.vanishes₀ S.closed_π.deg h

theorem RawGE.sub (h : A.RawGE i) (S : A.Sub) : S.sub.RawGE i :=
  S.monic_ι.ge₀ S.closed_ι.deg h

theorem RawGE.quot (h : A.RawGE i) (S : A.Sub) : S.quot.RawGE i :=
  S.epic_π.ge₀ S.closed_π.deg h

theorem RawLE.sub (h : A.RawLE i) (S : A.Sub) : S.sub.RawLE i :=
  S.monic_ι.le₀ S.closed_ι.deg h

theorem RawLE.quot (h : A.RawLE i) (S : A.Sub) : S.quot.RawLE i :=
  S.epic_π.le₀ S.closed_π.deg h

theorem RawSingle.sub (h : A.RawSingle i) (S : A.Sub) : S.sub.RawSingle i :=
  S.monic_ι.single₀ S.closed_ι.deg h

theorem RawSingle.quot (h : A.RawSingle i) (S : A.Sub) : S.quot.RawSingle i :=
  S.epic_π.single₀ S.closed_π.deg h

theorem RawLE.raw (a : A.RawLE i) (b : B.RawGE j) : (A.raw B).GE (j-i) := by
  intro k ek u du
  refine raw.ext' fun x y ↦ ?_
  induction y using DG.induction with
  | add => simp [*]
  | deg n y d =>
    by_cases e : i < n
    · rw [a x e d,map_zero,map_zero]
    · exact b x (by omega) (raw.deg_iff'.mp du x d)

theorem RawGE.raw (a : A.RawGE i) (b : B.RawLE j) : (A.raw B).LE (j-i) := by
  intro k ek u du
  refine raw.ext' fun x y ↦ ?_
  induction y using DG.induction with
  | add => simp [*]
  | deg n y d =>
    by_cases e : n < i
    · rw [a x e d,map_zero,map_zero]
    · exact b x (by omega) (raw.deg_iff'.mp du x d)

theorem RawSingle.raw (a : A.RawSingle i) (b : B.RawSingle j) : (A.raw B).Single (j-i) :=
  DG.single_iff.mpr ⟨a.le.raw b.ge, a.ge.raw b.le⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
