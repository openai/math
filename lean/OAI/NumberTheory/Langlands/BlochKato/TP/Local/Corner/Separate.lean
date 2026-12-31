module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Corner.Germ
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Corner.Reduction
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Corner.Pulse
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Corner.Tracks
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Corner.Board.Repeat
import Mathlib.Tactic.Linarith

/-!
# Corner: phase separators

Use Tracks to distinguish phases by two displacement routes with
strict padding. At the corresponding phase, we can travel a beam along its
route preserving deep readout at one. Thus a common put is forced
into the corresponding endpoint band. These final bands are separated,
so we can act by either identity or zero as desired.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.Corner

open Filter Topology
variable {p : ℕ} [Fact p.Prime] {D : ℝ} {x : Ray p}
open ScriptWord

private theorem path {B : Board} {j n w}
    (R : Route (aperture B.i) (beat j x) n w)
    (short : w < beat j x - D) :
    ∀ k ≤ n, ∀ᶠ T in near D x, ∀ u, T.Beam u →
      (∀ b, u b ∈ (T.W.P.cut B.i).band 0 (0+1)) →
      ∃ v, T.Beam v ∧
        (∀ b, v b ∈ (T.W.P.cut B.i).band (R.lo k) (R.hi k)) ∧
        ∀ b, T.W.P.read B.i 1 w (v b) = T.W.P.read B.i 1 w (u b) := by
  have fit k (h : k ≤ n) :
      FitsMark B.i (R.lo k) (R.hi k - R.lo k) :=
    let f := R.fits k h
    ⟨f.1,sub_nonneg.mpr f.2.1, by rw [add_sub_cancel]; exact f.2.2⟩
  intro k hk
  induction k with
  | zero =>
    refine Eventually.of_forall (fun _ u h b => ⟨u,h,?_,fun _ => rfl⟩)
    rwa [R.lo0,R.hi0, ← zero_add (1:ℝ)]
  | succ k ih =>
    have le := Nat.le_of_succ_le hk
    have a := R.advance k hk
    have s := step D x j (w:=R.hi k - R.lo k) a.1
      (by rw [add_sub_cancel, add_sub_cancel]; exact a.2)
      ((R.size _ hk).trans_lt short) short
    filter_upwards [ih le, s, near.fresh D x B.i] with T h step fr u hu b
    obtain ⟨v,hv,bv,e⟩ := h _ hu b
    refine ⟨_, hv.map (T.W.put fr (R.lo (k+1)) (R.hi (k+1)-R.lo (k+1))),?_,?_⟩
    · intro z
      simpa only [add_sub_cancel] using T.W.j.put_band (fit _ hk) (v z)
    · intro z
      rw [T.jump hv fr (fit _ le) (fit _ hk) (by rwa [add_sub_cancel]) step (β:=1)
        (z:=1) (by simp),mul_one,e]

private theorem arrive {B : Board} {j n w b}
    (R : Route (aperture B.i) (beat j x) n w)
    (short : w < beat j x - D)
    (fit : FitsMark B.i b w) (left : b ≤ R.lo n) (right : R.hi n ≤ b+w) :
    ∀ᶠ T in near D x, ∀ u, T.Beam u →
      (∀ c, u c ∈ (T.W.P.cut B.i).band 0 (0+1)) →
      ∀ c, T.W.P.put B.i b w (u c) ∈ (T.W.P.cut B.i).band (R.lo n) (R.hi n) := by
  filter_upwards [path R short n le_rfl] with T k u h band c
  obtain ⟨v,_,m,e⟩ := k u h band
  have s := T.W.j.cut B.i
  have r := T.W.j.eq_put fit ⟨s.high_anti left (m c).1,s.low_mono right (m c).2⟩ (e c)
  exact r ▸ m c

private theorem two {y : Ray p} (m : ℕ) {i j : ℕ}
    (h : Tracks D ((p:ℝ)^i*x.h) ((p:ℝ)^j*y.h)) :
    ∃ a ∈ uses p (Set.Ioi m), germ D x a = 1 ∧ germ D y a = 0 := by
  rw [← zpow_natCast, ← zpow_natCast (p:ℝ) j] at h
  change Tracks D (beat i x) (beat j y) at h
  obtain ⟨A,pos,k⟩ := h
  obtain ⟨B,fresh,e⟩ := Board.fresh pos m
  rw [← e] at k
  obtain ⟨b,w,b0,w1,fit,sx,sy,n,R,S,l,mid,r⟩ := k
  have f : FitsMark B.i b w := ⟨b0,zero_le_one.trans w1,fit⟩
  have left := l.trans ((R.fits n le_rfl).2.1.trans mid)
  have right := mid.trans ((S.fits 1 le_rfl).2.1.trans r)
  let a : ScriptWord p := pen B.i (.read 1 w) *
    (pen B.i (.read 0 (R.hi n)) * pen B.i (.put b w))
  have u := pen_mem (p:=p) (s:=Set.Ioi m) fresh
  refine ⟨B.amplify a, B.amplify_mem fresh (mul_mem (u _) (mul_mem (u _) (u _))),?_,?_⟩
  · rw [← map_one (germ D x),germ_eq]
    filter_upwards [arrive (B:=B) R sx f l right,near.fresh D x B.i] with T k fr s h c
    rw [map_one,Module.End.one_apply]
    refine B.amplify_run T fr ?_ h
    intro v hv low band
    simp only [a,map_mul,T.pen,Pens.run_read,Pens.run_put,Module.End.mul_apply]
    erw [Sweep.mem_low.mp (k v hv band c).2,T.W.j.read_put_apply f]
    exact T.W.j.read_fix _ ((T.W.j.cut _).low_mono w1 (low c))
  · rw [← map_zero (germ D y),germ_eq]
    filter_upwards [arrive (B:=B) S sy f left r,near.fresh D y B.i] with T k fr s h c
    rw [map_zero,LinearMap.zero_apply, ← h.zero]
    refine B.amplify_run T fr ?_ h
    intro v hv _ band
    simp only [a,map_mul,T.pen,Pens.run_read,Pens.run_put,Module.End.mul_apply]
    erw [Sweep.mem_high.mp ((T.W.j.cut _).high_anti mid (k v hv band c).1),map_zero,hv.zero]

private theorem face {v w : Face p} (h : v ≠ w) : ∃ U : Spot p, v ∈ U ∧ w ∉ U := by
  by_contra! k
  apply h
  apply Face.ext
  ext z
  let U : Spot p := ⟨{t | t.eval z = v.eval z}, (Face.step_eval p z).map (· = v.eval z)⟩
  rw [← v.norm_eval, ← w.norm_eval,show w.eval z = v.eval z from k U rfl]

theorem separates (D : ℝ) (m : ℕ) :
    (patch D).Separates (uses p (Set.Ioi m)) := by
  intro x y ne
  change ∃ a ∈ _, germ D x a = 1 ∧ germ D y a = 0
  by_cases e : x.face = y.face
  · have mem (z : Ray p) : z.h ∈ Set.Ioc (1/(p:ℝ)) 1 :=
      ⟨by rw [one_div]; exact z.inv_lt_h,z.h_le_one⟩
    have n : x.h ≠ y.h :=
      fun h => ne (Ray.ext e (neg_injective (Real.exp_injective h)))
    rcases exists_tracks Fact.out (mem x) (mem y) n D with ⟨_,_,h⟩|⟨_,_,h⟩
    · exact two m h
    obtain ⟨a,u,o,z⟩ := two (x:=y) (y:=x) m h
    exact ⟨1-a,sub_mem (one_mem _) u,by rw [map_sub,map_one,z,sub_zero],
      by rw [map_sub,map_one,o,sub_self]⟩
  · classical
    obtain ⟨U,u,v⟩ := face e
    exact ⟨_,bit_mem _ U,by rw [bit,ite_eq_left u], by rw [bit,ite_eq_right v]⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.Corner
