module

public import OAI.NumberTheory.BSD.RADCOM.C04.Completion.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Spec.Basic
public import OAI.NumberTheory.BSD.RADCOM.C03.Quotient.Cost

/-!
# Late slot quotients
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Completion
open Sheet Coh Filter Topology

variable {W : Coh} [W.Here]

structure Seed (W : Coh) [W.Here] where
  T : W.C.Radial
  P : GoodSet
  c : ℝ
  K : Box → ℝ → W.G.Cut
  h : T.LateKernels P c K
  a : Nat.Primes
  b : Nat.Primes
  ha : a ∈ P
  hb : b ∈ P
  ab : a ≠ b

namespace Seed

variable (s : Seed W)

def U (B : Box) (w : ℝ) := W.post (s.T.obj w) (s.K B w)

def π (B : Box) (w : ℝ) := W.proj (s.T.obj w) (s.K B w)

def rad (B : Box) (p : Nat.Primes) (u v : ℝ) :=
  W.postMap (s.T.rad p u v) (s.K B u) (s.K B v)

open Classical in
def res (B A : Box) (w : ℝ) :=
  if A ≤ B then W.postMap (s.T.obj w).id (s.K B w) (s.K A w)
  else (s.U B w).zero (s.U A w)

def slope (B : Box) := s.T.mult * B.vol
def size (B : Box) := s.T.mult * B.mass

theorem Tape_on (e : RadialE) : s.T.arr e :ₒ s.T.obj e.src ⟶ s.T.obj e.tgt :=
  s.h.tape.valid e

@[wt] theorem src_Tape (e : RadialE) : (s.T.arr e).src = s.T.obj e.src := (s.Tape_on ..).src
@[wt] theorem tgt_Tape (e : RadialE) : (s.T.arr e).tgt = s.T.obj e.tgt := (s.Tape_on ..).tgt

theorem π_on (B : Box) (w : ℝ) : s.π B w :ₒ s.T.obj w ⟶ s.U B w :=
  W.proj_on ..

@[wt] theorem src_π (B : Box) (w : ℝ) : (s.π B w).src = s.T.obj w := (s.π_on ..).src
@[wt] theorem tgt_π (B : Box) (w : ℝ) : (s.π B w).tgt = s.U B w := (s.π_on ..).tgt

theorem rad_on (B) (p) (u v) : s.rad B p u v :ₒ s.U B u ⟶ s.U B v :=
  W.postMap_on (s.h.tape.valid.rad ..) ..

@[wt] theorem src_rad (B) (p) (u v) : (s.rad B p u v).src = s.U B u := (s.rad_on ..).src
@[wt] theorem tgt_rad (B) (p) (u v) : (s.rad B p u v).tgt = s.U B v := (s.rad_on ..).tgt

theorem res_on (B A) (w) : s.res B A w :ₒ s.U B w ⟶ s.U A w :=
  by
    unfold res
    split
    · exact W.postMap_on (by wt) ..
    · wt

@[wt] theorem src_res (B A) (w) : (s.res B A w).src = s.U B w := (s.res_on ..).src
@[wt] theorem tgt_res (B A) (w) : (s.res B A w).tgt = s.U A w := (s.res_on ..).tgt

@[wt] theorem epi_π (B) (w) : (s.π B w).Epi := W.epi_proj ..
@[wt] theorem bundle_T (w) : W.Bundle (s.T.obj w) := s.h.tape.bundle w

structure Ready (B : Box) (u : ℝ) : Prop where
  reg : W.Reg (s.T.obj u) (s.K B u)
  rank : W.r (s.U B u) = s.size B
  bound : W.d (s.U B u) ≤ s.slope B * (u + s.c * B.allowance)
  rad : ∀ p ∈ s.P, ∀ v ≥ u,
    (W.η.arr (s.T.rad p u v)).map (s.K B u) ≤ s.K B v

structure Good (B : Box) (u : ℝ) : Prop extends s.Ready B u where
  up (v : ℝ) (le : u ≤ v) : s.Ready B v

theorem good (B) : ∀ᶠ u in atTop, s.Good B u := by
  have : ∀ᶠ u in atTop, s.Ready B u := by
    filter_upwards [s.h.reg B, s.h.codim B, s.h.bound B, s.h.radix B] with u r c d h
    exact ⟨r,r.codim.symm.trans c,r.qdeg ▸ d,h⟩
  obtain ⟨w,hw⟩ := eventually_atTop.mp this
  filter_upwards [eventually_ge_atTop w] with u hu
  exact ⟨hw _ hu, fun v le ↦ hw _ (hu.trans le)⟩

variable {s} {B A D : Box} {u v v' w : ℝ} {p q : Nat.Primes}

theorem Good.mono (g : s.Good B u) (le : u ≤ v) : s.Good B v :=
  ⟨g.up _ le, fun _ h ↦ g.up _ (le.trans h)⟩

@[wt_fwd] theorem Good.bundle (g : s.Good B u) : W.Bundle (s.U B u) := g.reg.bundle_post

open Arr (comp_assoc comp_id id_comp zero_comp comp_zero)

theorem rad_π (gu : s.Good B u) (gv : s.Good B v) (p : Nat.Primes) :
    s.rad B p u v ⊚ s.π B u = s.π B v ⊚ s.T.rad p u v := by
  refine W.postMap_proj (s.h.tape.valid.rad ..) gu.reg gv.reg ?_
  by_cases h : p ∈ s.P ∧ u ≤ v
  · exact gu.rad _ h.1 _ h.2
  · rw [s.h.tape.rad_zero h,W.η.arr_zeroT]
    simp

theorem rad_zero (gu : s.Good B u) (gv : s.Good B v) (h : ¬ (p ∈ s.P ∧ u ≤ v)) :
    s.rad B p u v = (s.U B u).zero (s.U B v) := by
  refine (s.epi_π B u).cancel (by wt) (by wt) ?_
  rwₒ [rad_π gu gv, s.h.tape.rad_zero h, comp_zero, zero_comp]
  wt

theorem rad_self (s : Seed W) (B) (hp : p ∈ s.P) (u) :
    s.rad B p u u = (s.U B u).id := by
  rw [rad, s.h.tape.rad_self hp, W.postMap_id]
  rfl

theorem rad_comp (gu : s.Good B u) (p : Nat.Primes) (l : u ≤ v) (l' : v ≤ w) :
    s.rad B p v w ⊚ s.rad B p u v = s.rad B p u w := by
  have gv := gu.mono l
  have gw := gv.mono l'
  refine (s.epi_π B u).cancel (by wt) (by wt) ?_
  rwₒ [comp_assoc, rad_π gu gv, ← comp_assoc, rad_π gv gw, comp_assoc, s.h.tape.rad_comp p l l',
    rad_π gu gw]

theorem rad_comm (gu : s.Good B u) (gv : s.Good B v) (gv' : s.Good B v') (gw : s.Good B w)
    (p q : Nat.Primes) (h : v-u = w-v') :
    s.rad B q v w ⊚ s.rad B p u v = s.rad B p v' w ⊚ s.rad B q u v' := by
  refine (s.epi_π B u).cancel (by wt) (by wt) ?_
  rwₒ [comp_assoc, rad_π gu gv, ← comp_assoc, rad_π gv gw, comp_assoc, s.h.tape.rad_comm p q h,
    ← comp_assoc, ← rad_π gv' gw, comp_assoc, ← rad_π gu gv', ← comp_assoc]

theorem res_zero (s : Seed W) (h : ¬ A ≤ B) (u) :
    s.res B A u = (s.U B u).zero (s.U A u) :=
  ite_eq_right h

theorem res_self (s : Seed W) (B) (u) :
    s.res B B u = (s.U B u).id := by
  rw [res,ite_eq_left le_rfl,W.postMap_id]
  rfl

structure Step (s : Seed W) (B A : Box) (u : ℝ) : Prop where
  src : s.Good B u
  tgt : s.Good A u
  comm : A ≤ B → s.res B A u ⊚ s.π B u = s.π A u

theorem step (s : Seed W) (B A) : ∀ᶠ u in atTop, s.Step B A u := by
  by_cases h : A ≤ B
  · filter_upwards [s.good B,s.good A,s.h.mono h] with u gb ga mono
    refine ⟨gb,ga,fun _ ↦ ?_⟩
    have l : (W.η.arr (s.T.obj u).id).map (s.K B u) ≤ s.K A u := by
      rw [W.η.arr_idT,Ob.map_id]
      exact inf_le_left.trans mono
    rwₒ [res, ite_eq_left h, π, W.postMap_proj _ gb.reg ga.reg l, comp_id]
    rfl
  · filter_upwards [s.good B,s.good A] with u gb ga
    exact ⟨gb,ga,fun e ↦ absurd e h⟩

theorem res_comp (b : s.Step B A u) (a : s.Step A D u) (d : s.Step B D u)
    (ha : A ≤ B) (hd : D ≤ A) :
    s.res A D u ⊚ s.res B A u = s.res B D u := by
  refine (s.epi_π B u).cancel (by wt) (by wt) ?_
  rwₒ [comp_assoc,b.comm ha,a.comm hd,d.comm (hd.trans ha)]

theorem res_rad (gu : s.Step B A u) (gv : s.Step B A v) (p : Nat.Primes) :
    s.res B A v ⊚ s.rad B p u v = s.rad A p u v ⊚ s.res B A u := by
  by_cases h : A ≤ B
  · refine (s.epi_π B u).cancel (by wt) (by wt) ?_
    rwₒ [comp_assoc,rad_π gu.src gv.src,← comp_assoc,gv.comm h,comp_assoc,gu.comm h,
      rad_π gu.tgt gv.tgt]
  · rwₒ [s.res_zero h,s.res_zero h,zero_comp,comp_zero]
    wt

theorem ker_eta_π (g : s.Good B u) :
    (W.η.arr (s.π B u)).ker = s.K B u := by
  rw [π, g.reg.eta_proj, Ob.ker_proj g.reg.le]

theorem ker_red_π (g : s.Good B u) {d : ℝ} (hd : 0 ≤ d) :
    ((W.place p).redArr d (s.π B u)).ker = (W.place p).spec d (s.T.obj u) (s.K B u) :=
  g.reg.ker_red_proj (W.place p) hd

end Seed
end OAI.NumberTheory.BSD.RADCOM.Completion
