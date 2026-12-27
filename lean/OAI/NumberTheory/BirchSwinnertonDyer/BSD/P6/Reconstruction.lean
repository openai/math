module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Recon.Query
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Precision.Stable
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.MomentBasic

/-!
# Prefix reconstruction

Given the query protocol, construct a Del 0 arrow by summing
successive differences in the universal probe. Input-output gap
is paid because the reading at precision n (at a given entry) is
extended by zero across large gaps.
Finally the universal comparison ensures the arrow is correct
at *every* paid pair, including stability.
-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P3.Vol P4 BSD.Bound Log

variable {I J K : Type}


namespace P6
open Motion
namespace Recon

variable {e : Epoch} {s : Finset ℝ} {b : Bgt I} {X Y : PCat (e.base s b)}
variable {L : ℝ} {c : Bgt J} {r : J → I} {h : b.Change c r}
  {p : Spend c} {d k : Rise c.u}


namespace Un

variable (O : Oracle X Y L)

private abbrev gap (L : ℝ) (z : Z X Y) :=
  PMatrix.drop 0 z / (L * b.rate z.i)

private lemma band (hL : 1 ≤ L) (z : Z X Y) (n : ℕ) (hz : F O (z,n) ≠ 0) :
    gap L z ≤ n + 4 := by
  let t := L * b.rate z.i
  have ht : 1 ≤ t := one_le_mul_of_one_le_of_one_le hL (b.one_le_rate _)
  let k := K₀ X Y L (z,n)
  have hk : (k : ℝ) ≤ z.dy + t + 1 := by
    change (↑(max z.dy ⌈t⌉₊) : ℝ) ≤ _
    rw [Nat.cast_max]
    have := Nat.ceil_lt_add_one (show 0 ≤ t by positivity)
    exact max_le (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) z.dy])
  have hd : z.dx ≤ D X Y L (z,n) := by
    by_contra hh
    apply hz
    unfold F
    rw [Card.read,dite_eq_right]
    exact hh
  have he : (z.dx : ℝ) < k + t * (n+1) + 1 :=
    (Nat.cast_le.mpr hd).trans_lt (Nat.ceil_lt_add_one (by positivity))
  refine (div_le_iff₀ (by positivity : 0 < t)).mpr (max_le ?_ (by positivity))
  rw [neg_zero, Real.exp_zero, one_mul]
  linarith

lemma assemble (hL : 1 ≤ L) :
    ∃ G : PMatrix (End (Formal.of e.R.W.arch)) Y.l X.l,
      G.Supported (e.base s b) ∧ G.Delay (e.base s b) 0 ∧
      Close ((q X Y).atZone e s).base (fun x => G.entry x.1) (F O) := by
  obtain ⟨a,ha,D,hD,h₁⟩ := adjacent O hL
  obtain ⟨E,hE,h₂⟩ := (R O).tame (row X Y L) (fun x => x.1.col)
  let B := max D E
  have h₁' : PMWeight (u X Y) (fun _ => -B * 0) (fun x => B * b.roof x.1.i)
      (fun x => -a * x.2) (delta (F O)) :=
    weaken (le_max_left ..) le_rfl h₁
  have h₂' : PMWeight (u X Y) (fun _ => -B * 0) (fun x => B * b.roof x.1.i)
      (fun x => -0 * x.2) (F O) :=
    weaken (le_max_right ..) le_rfl h₂
  simp only [neg_zero,zero_mul] at h₂'
  have hu : Poly (v X Y) (fun z => u X Y (z,0)) := by
    simpa [u,extra] using (Poly.refl (v X Y)).abs
  obtain ⟨f,hf,hw,hc⟩ := telescope (u := v X Y) (F := F O)
    (a := fun _ => -B * 0) (b := fun z => B * b.roof z.i) ha
    ((h₂'.reindex _).mono hu) h₁' (gap L)
    (fun z => div_nonneg (PMatrix.drop_nonneg ..) (mul_nonneg (by positivity) (b.rate_pos _).le))
    4 (band O hL)
  refine ⟨PMatrix.of (fun i r m => f ⟨i,r,m⟩), ?_, ?_, a/2, half_pos ha, B, by unfold B; positivity, hc⟩
  · intro i r m n
    let z : Z X Y := ⟨i,r,m⟩
    exact ((e.base s b).closed i).mem_of_tendsto ((continuous_apply n).continuousAt.tendsto.comp (hf z))
      (Filter.Eventually.of_forall fun j => (R O).support (z,j) (row X Y L (z,j)) m n)
  · let T := max (max 1 B) (L/(a/2))
    have hT : 1 ≤ T := (le_max_left _ _).trans (le_max_left ..)
    have hB : B ≤ T := (le_max_right _ _).trans (le_max_left ..)
    have hLa : L ≤ T * (a/2) := (div_le_iff₀ (half_pos ha)).mp (le_max_right ..)
    rw [mul_zero] at hw
    refine ⟨T,hT,by positivity,(hw.relax (fun _ => le_rfl) (fun z =>
      mul_le_mul_of_nonneg_right hB (b.roof_pos _).le)).of_le (fun z => ?_)⟩
    change -(a/2) * (PMatrix.drop 0 z / (L * b.rate z.i)) ≤
      -PMatrix.drop 0 z / (T * b.rate z.i)
    have := b.rate_pos z.i
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hLa (PMatrix.drop_nonneg 0 z)]

end Un


namespace Oracle

/-- The reconstructed arrow solves every paid request. -/
structure Solves (O : Oracle X Y L) (f : X ⟶ Y) : Prop where
  del : Del 0 f
  cut {J : Type} {c : Bgt J} {r : J → I} {h : b.Change c r}
      {p : Spend c} {d k : Rise c.u} (H : Paid L h p d k) :
    (p.atZone e s).cut d k ((along e s h).map f) (fun _ => del.map _) = O.answer H

/-- Reconstruction theorem. -/
theorem reconstruct (O : Oracle X Y L) (hL : 1 ≤ L) :
    ∃ f, O.Solves f := by
  obtain ⟨G,hs,hd,hc⟩ := Un.assemble O hL
  obtain ⟨f,hf,hm⟩ := project hs hd
  exact ⟨f,hf,fun H => Un.recovers O hL hs hc hf hm H⟩

end Oracle

lemma Paid.raise {d' : Rise c.u} (H : Paid L h p d k) (hd : d ≤ d') : Paid L h p d' k :=
  ⟨H.high,fun j => (H.wide j).trans (Nat.cast_le.mpr (hd j))⟩

lemma Paid.le (H : Paid L h p d k) (hL : 1 ≤ L) : k ≤ d :=
  fun j => Nat.cast_le.mp (le_trans (le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg (by positivity) (b.rate_pos _).le)
      (add_nonneg (p.nonneg j) (by positivity)))) (H.wide j))

lemma fee_bound (L : ℝ) (h : b.Change c r) :
    ExpLin c.u (fun j => L * b.rate (r j)) :=
  (ExpLin.const ..).mul ((b.rate_bound.comp _).mono h.param)

lemma raise_for (L : ℝ) (h : b.Change c r) (p : Spend c)
    (k : Rise c.u) (hk : ∀ j, L * b.rate (r j) ≤ k j) :
    ∃ d : Rise c.u, Paid L h p d k := by
  obtain ⟨d,hd⟩ := Rise.exists_bound (k.bound.add ((fee_bound L h).mul
    (p.bound.add (ExpLin.const _ 1))))
  exact ⟨d,hk,hd⟩

lemma pay_more (L : ℝ) (h : b.Change c r) (p : Spend c) (d k : Rise c.u) :
    ∃ d' k', d ≤ d' ∧ k ≤ k' ∧ Paid L h p d' k' := by
  obtain ⟨m,hm⟩ := Rise.exists_bound (fee_bound L h)
  obtain ⟨n,hn⟩ := raise_for L h p (k ⊔ m)
    (fun j => (hm j).trans (Nat.cast_le.mpr (le_max_right ..)))
  exact ⟨d ⊔ n,k ⊔ m,le_sup_left,le_sup_left,hn.raise le_sup_right⟩

end Recon

theorem Spend.stable_more {e : Epoch} {s : Finset ℝ} {b : Bgt I} {X Y : PCat (e.base s b)}
    (p : Spend b) {f : X ⟶ Y} (hf : (p.atZone e s).Ok f) (d k : Rise b.u) :
    ∃ d' : Rise b.u, d ≤ d' ∧ (p.atZone e s).Stable d' k f := by
  obtain ⟨a,ha⟩ := f.bounded
  obtain ⟨m,hm⟩ := Rise.exists_bound
    (((ExpLin.const _ (Real.exp (-a))).mul k.bound).add (p.bound.mul b.rate_bound))
  refine ⟨d ⊔ m,le_sup_left,Precision.Clear.stable ⟨1,zero_lt_one,fun i => ?_⟩ hf ha⟩
  rw [one_mul]
  exact (hm i).trans (Nat.cast_le.mpr (le_max_right ..))


namespace Recon

variable {e : Epoch} {s : Finset ℝ} {b : Bgt I} {X Y : PCat (e.base s b)}
variable {L : ℝ} {c : Bgt J} {r : J → I} {h : b.Change c r}
  {p : Spend c} {d k : Rise c.u}

namespace Oracle

variable {O : Oracle X Y L} {f : X ⟶ Y}

/-- Even for smaller fees than in reconstruction, oracle answers
compatible with the prescribed answers are correct, with stability. -/
lemma Solves.recover (hf : O.Solves f)
    (A : (p.atZone e s).obj ((along e s h).obj X) d ⟶
      (p.atZone e s).obj ((along e s h).obj Y) k)
    (ha : ∀ {d' k' : Rise c.u} (H : Paid L h p d' k'), d ≤ d' → k ≤ k' →
      O.answer H ≫ (p.atZone e s).π _ k' k = (p.atZone e s).π _ d' d ≫ A) :
    (p.atZone e s).Stable d k ((along e s h).map f) ∧
    (p.atZone e s).cut d k ((along e s h).map f) (fun _ => hf.del.map _) = A := by
  obtain ⟨m,hd,hs⟩ := p.stable_more (f := (along e s h).map f) (fun _ => hf.del.map _) d k
  obtain ⟨d',k',hm,hk,H⟩ := pay_more L h p m k
  have hd' := hd.trans hm
  have t := ha H hd' hk
  rw [← hf.cut, Precision.cut_π _ _ hk] at t
  have he := (p.atZone e s).π_cut hs.ok (k := k.level) hd'
  rw [t, Precision.π_split_assoc _ _ hd'] at he
  rw [he] at t
  exact ⟨(hs.mono hm le_rfl).descend hd' t.symm,he.symm⟩

lemma Solves.stable (hf : O.Solves f) (H : Paid L h p d k) :
    (p.atZone e s).Stable d k ((along e s h).map f) := by
  refine (hf.recover (O.answer H) ?_).1
  intro d' k' H' hd hk
  exact (O.step H p.change_id H' hd hk).trans
    (congrArg (fun g => (p.atZone e s).π _ d' d ≫ g) (Reindex.id_map _))

lemma Solves.unique (hf : O.Solves f) {g} (hg : O.Solves g) : f = g := by
  apply PCat.point_ext
  intro i
  change (along e s (b.change_point i)).map f = (along e s (b.change_point i)).map g
  obtain ⟨d,k,hd,hk,H⟩ := pay_more L (Trial.const b i) Trial.p Trial.low Trial.low
  exact Trial.detect hd hk ((hf.cut H).trans (hg.cut H).symm)

end Oracle
end Recon
end P6
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
