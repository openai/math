module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Engine.Sharp


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid

open Finset Real
variable {F : Level}

namespace Spot

variable {S : Spot F}

/-- Approximate a local integer through its leading digit. -/
lemma approx {a} (h : S.OK a) (ha : a ≠ 0) :
    ∃ c, IntAt F c ∧ S.abs c = S.abs a ∧ S.abs (c-a) < S.abs a := by
  let D := S.digits
  obtain ⟨d,hd,u,hd'⟩ := D.clear_family (fun _ : Unit ↦ h)
  have ok := S.int_ok hd
  have ne := (D.unit_iff ok).mpr u
  let v := Units.mk0 _ ne
  obtain ⟨n,en⟩ := Nat.exists_eq_succ_of_ne_zero (orderOf_pos v).ne'
  have im : D.red d ^ n.succ = 1 := by
    rw [← en]
    change v.val ^ _ = _; rw [← Units.val_pow_eq_pow_val,pow_orderOf_eq_one]; rfl
  have p (i : ℕ) : S.OK (d^i) ∧ D.red (d^i) = D.red d ^ i := by
    induction i with
    | zero => simp [D.one,S.one_ok]
    | succ i ih =>
      rw [pow_succ,pow_succ]
      exact ⟨ih.1.mul ok,by rw [D.mul ih.1 ok,ih.2]⟩
  have lt : S.abs (d^(n+1) - 1) < 1 :=
    (D.zero_iff ((p _).1.sub S.one_ok)).mp
      (by rw [D.sub (p _).1 S.one_ok,D.one,(p _).2,im,sub_self])
  refine ⟨d^(n+1)*a,?_,by simp [u],?_⟩
  · rw [pow_succ, mul_assoc]
    exact ⟨mul_mem (pow_mem hd.1 _) (hd' ()).1,(hd.2.pow _).mul (hd' ()).2⟩
  · rw [← sub_one_mul,map_mul]
    exact mul_lt_of_lt_one_left (S.abs.pos ha) lt

end Spot

variable {K : Type} [Fintype K] {pens : K → Pencil}

namespace Site

variable {L : Site F pens} {β : Tilt K}
  {s t : Sec pens} {z : ℝ} {j : K → ℕ}

open Filter Topology

lemma value_strict (hp : β.Positive) (ent : s.Entire)
    (h : ∀ j, L.S.abs (Sec.tay L.pt j s) < exp (β.dot j-z)) :
    ∃ y > z, L.Value β s y := by
  choose n hn using fun k ↦ exists_nat_gt ((z+1)/β k)
  have localEv (j) : ∀ᶠ y in 𝓝 z, L.S.abs (Sec.tay L.pt j s) ≤ exp (β.dot j-y) :=
    (show Continuous (fun y ↦ exp (β.dot j-y)) from by fun_prop).continuousAt.eventually
      (le_mem_nhds (h j))
  have ev : ∀ᶠ y in 𝓝 z, L.Value β s y := by
    classical
    filter_upwards [gt_mem_nhds (show z < z+1 by linarith),
      (Set.Finite.pi (fun k ↦ Set.finite_Iic (n k))).eventually_all.mpr (fun j _ ↦ localEv j)]
      with y hy g j
    by_cases hj : β.dot j ≤ z+1
    · refine g j (fun k _ ↦ Nat.cast_le (α := ℝ) |>.mp ?_)
      have le : β k * j k ≤ β.dot j :=
        single_le_sum (f := fun i ↦ β i * j i)
          (fun i _ ↦ mul_nonneg (β.nonneg i) (Nat.cast_nonneg _)) (mem_univ k)
      exact ((le_div_iff₀' (hp k)).mpr (le.trans hj)).trans (hn k).le
    · exact (tay_integral ent j).trans (one_le_exp_iff.mpr (by linarith))
  exact ((eventually_mem_nhdsWithin (s := Set.Ioi z)).and (eventually_nhdsWithin_of_eventually_nhds ev)).exists

/-- Match the unique least index against an integral section t
with unit leading coefficient. -/
lemma match_leading (sEnt : s.Entire) (sF : s.AtLevel F)
    (tEnt : t.Entire) (tF : t.AtLevel F)
    (hs : L.Peak β s z j) (ht : L.Peak β t (β.dot j) j) :
    ∃ c, IntAt F c ∧ c ≠ 0 ∧ L.S.depth c + β.dot j = z ∧
      ∀ i, L.S.abs (Sec.tay L.pt i (c • t - s)) < exp (β.dot i-z) := by
  let a := Sec.tay L.pt j s * (Sec.tay L.pt j t)⁻¹
  have ok : L.S.OK a :=
    (tay_ok sEnt sF j).mul ((tay_ok tEnt tF j).inv ht.unit)
  obtain ⟨c,hc,w,diff⟩ := Spot.approx ok (mul_ne_zero hs.ne (inv_ne_zero ht.ne))
  have v : L.S.abs a = exp (β.dot j-z) := by
    rw [show a = _ from rfl, map_mul,hs.top,map_inv₀,ht.unit,inv_one,mul_one]
  have wc := w.trans v
  refine ⟨c,hc,?_,by simp [Spot.depth,wc], fun i ↦ ?_⟩
  · exact fun e ↦ (exp_pos _).ne' (wc.symm.trans (by simp [e]))
  rw [map_sub,map_smul,smul_eq_mul]
  obtain rfl|ne := eq_or_ne j i
  · rw [show _ - Sec.tay L.pt j s = (c-a) * Sec.tay L.pt j t by
      rw [sub_mul]; simp [a,ht.ne], map_mul,ht.unit,mul_one]
    exact diff.trans_eq v

  rw [sub_eq_add_neg]
  refine (L.S.ultra _ _).trans_lt (max_lt ?_ ?_)
  · rw [map_mul,wc]
    exact (mul_lt_mul_of_pos_left (ht.strict _ ne.symm) (exp_pos _)).trans_eq
      (by rw [← exp_add]; congr 1; ring)
  · rw [L.S.abs.map_neg]; exact hs.strict _ ne.symm

end Site

open _root_.CategoryTheory CategoryTheory SharedCat

universe v u

namespace Engine

variable {C : Type u} [Category.{v} C] [Abelian C] [LengthInf C] {X : C}
  [SubobjectComplete C] [DecidableEq K]
  (G : Engine pens X) (L : Site F pens) (β : Tilt K)

private def Match (b : K → ℚ) (j : K → ℕ) : Prop :=
  ∃ t, G.Sharp L β t b (β.dot j) ∧ t.AtLevel F ∧ L.Peak β t (β.dot j) j

variable [SubobjectUpper C]

private lemma base : G.Match L β 0 0 := by
  refine ⟨1,?_,.one,?_⟩
  · simpa using Sharp.one G L β
  · simpa using (Site.peak_one (L := L) (β := β))

private lemma mul {a b i j} (h : G.Match L β a i) (g : G.Match L β b j) :
    G.Match L β (a+b) (i+j) := by
  obtain ⟨s,hs,sl,sp⟩ := h
  obtain ⟨t,ht,tl,tp⟩ := g
  refine ⟨s*t,?_,sl.mul (fun k ↦ (L.A k).level) tl,?_⟩
  · simpa using hs.mul ht
  · simpa using sp.mul tp

variable (small : β.Small) (pos : β.Positive)
include small pos

private lemma axis (k : K) {M j : ℕ}
    (d : (L.A k).d * (pens k).deg ∣ j) (le : j ≤ M) (w : (L.A k).d * (pens k).deg ∣ M) :
    G.Match L β (mark k M) (Pi.single k j) := by
  let D := (L.A k).d * (pens k).deg
  let slot (a i : ℕ) := G.Match L β (mark k a) (Pi.single k i)
  have hu : slot D D :=
    ⟨L.u k, by simpa [D,Site.span] using Sharp.u G L β k,
      Site.level_incl (L.A k).u_spike.level,
      by simpa [Site.u,D] using Site.incl_peak (L.A k).u_spike small pos⟩
  have he : slot D 0 :=
    ⟨L.e k, by simpa [D,Site.span] using Sharp.e G L β k,
      Site.level_incl (L.A k).e_spike.level,
      by simpa [Site.e] using Site.incl_peak (L.A k).e_spike small pos⟩
  have times {a i b j} (f : slot a i) (g : slot b j) : slot (a+b) (i+j) := by
    unfold slot; rw [Nat.cast_add,mark_add,Pi.single_add]
    exact mul G L β f g
  have rep {a i} (f : slot a i) (n : ℕ) : slot (a*n) (i*n) := by
    induction n with
    | zero => simpa [slot] using base G L β
    | succ n ih => rw [Nat.mul_succ,Nat.mul_succ]; exact times ih f
  obtain ⟨e,h⟩ := Nat.dvd_sub w d
  rw [show M = j + D*e by rw [← h]; omega]
  obtain ⟨u,rfl⟩ := d
  have g := times (rep hu u) (rep he e)
  rw [zero_mul,add_zero] at g
  exact g

private lemma monoMatch {n j : K → ℕ} (gear : L.Gears n)
    (d : ∀ k, (L.A k).d * (pens k).deg ∣ j k)
    (le : ∀ k, j k ≤ n k * (pens k).deg) :
    G.Match L β (breadth pens n) j := by
  rw [← sum_mark (breadth pens n), show j = ∑ k, Pi.single k (j k) by
    ext; simp [sum_pi_single]]
  generalize (univ : Finset K) = s
  induction s using Finset.induction_on with
  | empty => simpa using base G L β
  | @insert k s ne ih =>
    rw [sum_insert ne,sum_insert ne]
    refine mul G L β ?_ ih
    simpa [breadth] using axis G L β small pos k (d k) (le k)
      (mul_dvd_mul (gear k) dvd_rfl)

omit small pos [SubobjectUpper C] [SubobjectComplete C] [DecidableEq K] [Fintype K] in
private lemma entire {a} {s : Sec pens} (h : Valid a s) : s.Entire := by
  obtain rfl|ne := eq_or_ne s 0
  · simp [Sec.Entire,isIntegral_zero]
  obtain ⟨w,-,rfl⟩ := h.lift ne
  exact w.entire

private lemma sharp_aligned {s : Sec pens} {n z j}
    (pure : s.Pure n) (ent : s.Entire) (l : s.AtLevel F)
    (pk : L.Peak β s z j)
    (gear : L.Gears n) (div : ∀ k, (L.A k).d * (pens k).deg ∣ j k) :
    G.Sharp L β s (breadth pens n) z := by
  obtain ⟨t,h,tl,tp⟩ := monoMatch G L β small pos gear div
    (Site.peak_bounded gear small pos pure pk)
  obtain ⟨c,hc,ne,e,diff⟩ := Site.match_leading ent l (entire h.valid) tl pk tp
  have g := h.smul hc ne
  rw [e] at g
  have hs := Valid.of pure ent
  have dt := g.valid.sub hs
  obtain ⟨y,lt,v⟩ := Site.value_strict pos (entire dt) diff
  exact G.sharpen L β hs dt
    (fun _ ↦ G.gain_T L β hs l small pk.value)
    (fun _ ↦ G.gain_T L β dt ((tl.smul hc.1).sub l) small v)
    (by simpa) lt

/-- Unique least term implies exact value shift. -/
theorem sharp_peak {s : Sec pens} {b z j} (hs : Valid b s)
    (l : s.AtLevel F) (pk : L.Peak β s z j) :
    G.Sharp L β s b z := by
  have ne : s ≠ 0 := by
    rintro rfl
    exact pk.ne (by simp)
  obtain ⟨s,rfl,rfl⟩ := hs.lift ne
  obtain ⟨m,hm,-,div,gear⟩ := gear_up L 0
  refine Sharp.of_pow hs hm ?_
  rw [← breadth_scale]
  refine sharp_aligned G L β small pos (s.pure.pow m) (s.entire.pow m)
    (l.pow (fun k ↦ (L.A k).level) m) (pk.pow m) (gear _) fun k ↦ ?_
  rw [Pi.smul_apply,smul_eq_mul]
  exact dvd_mul_of_dvd_left (div k) _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Engine
