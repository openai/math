module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Rooms
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Differences

/-!
Abstract projective decompositions, and Segre operators.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

open BSD.Plate

namespace BSD.P6.PathMark.Character

variable {A B A' B' : M.Obj} {r : ℕ}

/-- The formal part of the PB theorem data. -/
structure Balcony (A B : M.Obj) (r : ℕ) where
  π : M B A
  h : M B B
  pure_π : π.Pure 0 0
  pure_h : h.Pure 2 1
  decomp : M.Decomp (fun i : Fin r => (h ^ i.val) ≫ᵐ π)

namespace Balcony
variable (b : Balcony A B r)

def pick (i : Fin r) := (b.h ^ i.val) ≫ᵐ b.π

theorem pure_pick (i : Fin r) : (b.pick i).Pure (2*i.val) i.val := by
  refine ((b.pure_h.pow i.val).comp₀ b.pure_π).rez ?_
  ext <;> simp [mul_comm]


theorem exists_β : ∃ q, M.PB b.pick q ∧ ∀ i, (q i).Pure (-(2*i.val)) (-(i.val:ℤ)) :=
  M.pb b.pick (fun i => 2*i.val) (fun i => i.val) b.pure_pick
    b.decomp.choose_spec.pull_bijective

def β : Fin r → M A B :=
  b.exists_β.choose

theorem pb : M.PB b.pick b.β :=
  b.exists_β.choose_spec.1

theorem pure_β (i : Fin r) : (b.β i).Pure (-(2*i.val)) (-(i.val:ℤ)) :=
  b.exists_β.choose_spec.2 i

theorem epi (hr : 0 < r) : b.π.Epi := by
  simpa [pick,M.one_def] using b.pb.epi ⟨0,hr⟩

def coef (i : Fin r) : M A A :=
  b.β i ≫ᵐ b.h.helix ≫ᵐ b.π

def last (hr : 0 < r) : Fin r := ⟨r-1,by omega⟩

def segre : M A A :=
  if hr : 0 < r then b.coef (last hr) else 1

theorem segre_eq (hr : 0 < r) : b.segre = b.coef (last hr) :=
  _root_.dite_eq_left hr

theorem nil : IsNilpotent b.h :=
  b.pure_h.nilpotent₂

theorem coef_deg (i : Fin r) : (b.coef i).KDeg 0 :=
  (((b.pure_β i).kDeg).comp
    ((b.pure_h.kDeg.helix b.nil).comp b.pure_π.kDeg)).rez (by omega)

theorem segre_deg : b.segre.KDeg 0 := by
  rw [segre]; split
  · exact b.coef_deg _
  · exact M.Deg.one


theorem coef_wt (i : Fin r) (m : ℤ) :
    (b.coef i).wt m = if m + i.val < 0 then 0 else
        b.β i ≫ᵐ (b.h ^ (m+i.val).toNat) ≫ᵐ b.π := by
  rw [coef,(b.pure_β i).weight.wt_comp,b.pure_π.weight.wt_pre₀,
    b.pure_h.wt_helix,sub_neg_eq_add]
  split <;> simp

theorem segre_wt (hr : 0 < r) (m : ℕ) :
    b.segre.wt m = b.β (last hr) ≫ᵐ (b.h ^ (r+m-1)) ≫ᵐ b.π := by
  rw [b.segre_eq hr,b.coef_wt,_root_.ite_eq_right (by omega)]
  rw [show ((m:ℤ)+(last hr).val).toNat=r+m-1 by simp [last]; omega]

theorem coef_low (i : Fin r) (m : ℤ) (hm : m ≤ 0) :
    (b.coef i).wt m = (1:M A A).wt m := by
  have w : (1:M A A).Wt 0 := M.Deg.one
  rw [coef_wt,w.wt_if]
  rcases hm.eq_or_lt with rfl|hm
  · rw [zero_add,_root_.ite_eq_right (by omega),Int.toNat_natCast, _root_.ite_eq_left rfl]
    exact b.pb.diag i
  · rw [_root_.ite_eq_right hm.ne]
    split
    · rfl
    · let j : Fin r := ⟨(m+i.val).toNat,by omega⟩
      have : j < i := show j.val < i.val by dsimp [j]; omega
      exact b.pb.off this.ne'

theorem segre_nil : IsNilpotent (1 - b.segre) := by
  have k : (1 - b.segre).KDeg 0 := M.Deg.one.sub b.segre_deg
  apply (k.coGE_k _).nilpotent
  intro m hm
  rw [M.wt_sub,segre,sub_eq_zero]
  split
  · exact (b.coef_low _ _ (by omega)).symm
  · rfl

/-- The character-forming combination of Segre. -/
def chi : M A A := b.segre.wake r

theorem chi_deg : b.chi.KDeg 0 :=
  b.segre_deg.wake b.segre_nil _

structure Map (b' : Balcony A' B' r) (u : M A A') (v : M B B') : Prop where
  base : v.Moves u b.π b'.π
  twist : v.Sync b.h b'.h

namespace Map

variable {b} {b' : Balcony A' B' r} {u : M A A'} {v : M B B'} (e : b.Map b' u v)
include e

theorem pick (i : Fin r) : v.Moves u (b.pick i) (b'.pick i) :=
  (e.twist.pow i.val).comp e.base

theorem β (i : Fin r) : u.Moves v (b.β i) (b'.β i) :=
  (b.pb.natural b'.pb v (fun _ => u) e.pick i).symm

theorem coef (i : Fin r) : u.Sync (b.coef i) (b'.coef i) :=
  (e.β i).comp ((e.twist.helix b.nil b'.nil).comp e.base)


theorem segre : u.Sync b.segre b'.segre := by
  unfold Balcony.segre
  split
  · exact e.coef _
  · exact M.Moves.one _

theorem chi (w : u.Wt 0) : u.Sync b.chi b'.chi :=
  e.segre.wake w (M.iso_of_nil b.segre_nil) (M.iso_of_nil b'.segre_nil) r

end Map

/-- A commuting operator upstairs inherits nilpotence from downstairs. -/
theorem kill {u : M A A} {v : M B B} (e : b.Map b u v) {n : ℕ} (h : u^n = 0) :
    v^n = 0 := by
  apply b.pb.coext
  intro i
  rw [((e.pick i).flip.pow n).flip.eq,h,M.comp_zero,M.zero_comp]

structure Seat (x : M A A) (s : M A B) : Prop where
  base : s ≫ᵐ b.π = 1
  twist : s.Sync x b.h

namespace Seat
variable {b} {x : M A A} {s : M A B} (e : b.Seat x s)
include e

theorem pick (i : Fin r) :
    s ≫ᵐ b.pick i = x ^ i.val := by
  rw [Balcony.pick,(e.twist.pow _).after,e.base,M.one_def,M.comp_id]

theorem eval (hx : IsNilpotent x) :
    Diff.val b.coef x = x.helix := by
  have h := b.pb.sum_right s
  have k := congrArg (· ≫ᵐ b.h.helix ≫ᵐ b.π) h
  simp_rw [← M.assoc s, e.pick] at k
  rw [M.sum_comp] at k
  simp_rw [M.assoc] at k
  rw [(e.twist.helix hx b.nil).after,e.base,M.one_def,M.comp_id] at k
  exact k

theorem mono : s.Mono :=
  M.mono_of_split b.π e.base

end Seat

variable {n : ℕ} (b : Balcony A B (n+1)) {s : M A B}

theorem factor (h : b.h^(n+1) = 0) (e : b.Seat 0 s) :
    b.β (Fin.last n) ≫ᵐ (b.h ^ n) = s := by
  apply b.pb.coext
  intro i
  rw [e.pick,M.assoc,pick,← M.assoc (b.h ^ n),← M.mul_def,← pow_add]
  rcases (Nat.zero_le i.val).eq_or_lt with k|k
  · rw [← k,pow_zero,add_zero]
    exact b.pb.diag (Fin.last n)
  · rw [pow_eq_zero_of_le (by omega : n+1 ≤ n+i.val) h,
      zero_pow k.ne',M.zero_comp,M.comp_zero]


/-- Cancellation used in regularity of differences of classes.
Here `b` is used for a deformation with a section. The
operator to cancel becomes `b.h - v` on the deformation. -/
theorem cancel {u : M A A} {v : M B B} (h : b.h^(n+1) = 0) (e : b.Seat 0 s)
    (g : b.Map b u v) (hu : u^n = 0)
    {x : M A A} {y : M B B} (f : s.Sync x y)
    (z : (b.h - v) * y = 0) : x = 0 := by
  rw [sub_mul,sub_eq_zero] at z
  have k (i : ℕ) : b.h^i * y = v^i * y := by
    induction i with
    | zero => simp
    | succ i ih =>
      have c : Commute v b.h := g.twist
      rw [pow_succ,mul_assoc,z,(c.pow_right i).symm.left_comm,ih,pow_succ',mul_assoc]
  apply e.mono
  rw [← f.eq,M.zero_comp,← b.factor h e,M.assoc,← M.mul_def _ y,k,b.kill g hu,zero_mul,M.comp_zero]

end Balcony

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Character
