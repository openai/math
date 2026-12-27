module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SelmerSha
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface.Fields.Bound
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface.Trace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Two.Root.Sel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface.Results

/-! Two-descent in the cubic example. -/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface

open P6.Star.Two NumberField Common

variable {K : Type} [Field K]

namespace Roots

variable (r : Roots K)

private lemma rhs_eq (x : K) :
    rhs r.W x = x * (x - r.u) * (x - r.v) := by
  rw [r.form_eq]
  simp [form, rhs, coeff2, coeff1, coeff0]
  ring

private def first : Root r.W := ⟨0, by simp [r.rhs_eq]⟩
private def second : Root r.W := ⟨r.u, by simp [r.rhs_eq]⟩

open Fields

private lemma atField [CharZero K] {F : Type}
    [NontriviallyNormedField F] [CharZero F] [CompleteSpace F]
    (i : K →+* F) {g : Sq K × Sq K} (h : g ∈ r.first.condition r.second i) :
    Witness (i r.u) (i r.v) (Sq.pairMap i g) := by
  obtain ⟨x, y, he, hy, hv⟩ :=
    (Root.mem_image_local ..).mp ((Root.mem_condition ..).mp h)
  refine ⟨x, y, hy, he.trans ((r.map i).rhs_eq x), hv.trans ?_⟩
  change (sc (x - i 0), sc (x - i r.u)) = _
  rw [map_zero, sub_zero]

variable [NumberField K] [Places K]

private abbrev S := r.first.sel r.second

private lemma bound [IsPrincipalIdealRing (𝓞 K)] (h : Close r.u r.v) (hs : AllSigns K)
    {ι : Type} [Finite ι] (j : ι → K →+* ℝ) (hj : Function.Injective j)
    (ha : ∀ s, 0 < j s r.u) (hb : ∀ s, 0 < j s r.v) :
    Nat.card r.S * 2 ^ Nat.card ι ≤
      2 ^ (InfinitePlace.nrRealPlaces K + InfinitePlace.nrComplexPlaces K) * 2 :=
  boundSel h hs j hj ha hb _
    (fun _ w v => r.atField _ (Root.sel_atFinite _ _ v w))
    (fun _ w i => r.atField _ (Root.sel_real _ _ i w))

private lemma tight (n : ℕ) (h : Nat.card r.S ≤ 2 ^ n * 4) (hr : n ≤ r.E.rank) :
    r.E.rank = n ∧ ∀ c : r.E.Sha, 2 • c = 0 → c = 0 :=
  Root.tight _ _ r.u_ne.symm n h hr

end Roots

variable [NumberField K]

namespace BaseField

private lemma boundD (s : BaseField K) [Places K] : Nat.card s.dr.S ≤ 4 := by
  have := s.pid
  have q : 0 < s.pos (s.b ^ 2) := by rw [map_pow]; exact pow_pos s.pos_b_pos _
  have h := s.dr.bound (Fields.close_sq s.primes) s.signs (fun _ : Unit => s.pos)
    (Function.injective_of_subsingleton _) (fun _ => s.pos_b_pos) (fun _ => q)
  rw [s.signature.1, s.signature.2, show Nat.card Unit = 1 from Nat.card_unique] at h
  omega

lemma rankD (s : BaseField K) : s.D.rank = 0 := by
  let := Places.canonical K
  exact (s.dr.tight 0 s.boundD (Nat.zero_le _)).1

lemma shaD (s : BaseField K) [Places K] : ∀ c : s.D.Sha, 2 • c = 0 → c = 0 :=
  (s.dr.tight 0 s.boundD (Nat.zero_le _)).2

end BaseField

namespace Intersection
variable {s : BaseField K} {M : Type} [Field M] [NumberField M] [Algebra K M]

private lemma boundEM (t : Intersection s M) [Places M] :
    Nat.card (s.emr M).S ≤ 8 := by
  have := t.pid
  let I := {i : M →+* ℝ // i.comp (algebraMap K M) = s.pos}
  let j : I → M →+* ℝ := Subtype.val
  have hw : (s.emr M).u = 1 := map_one _
  have he : Fields.Close (s.emr M).u (s.emr M).v := hw.symm ▸ Fields.close t.primes
  have ha (i) : 0 < j i (s.emr M).u := by rw [hw, map_one]; exact one_pos
  have hb (i) : 0 < j i (s.emr M).v := by
    change 0 < (i.val.comp (algebraMap K M)) s.b
    rw [i.property]
    exact s.pos_b_pos
  have h := (s.emr M).bound he t.signs j Subtype.val_injective ha hb
  rw [t.signature.1, t.signature.2, t.card_pos] at h
  omega

-- P is independent of torsion classes: those come from K and hence
-- have constant signs over s.pos.

private lemma tors_two {G : Type} [AddCommGroup G] (hc : Nat.card {x : G // 2 • x = 0} = 4)
    (hd : Nat.card (Submodule.torsion ℤ G) = 4) (x : G) (hx : x ∈ Submodule.torsion ℤ G) :
    2 • x = 0 := by
  let T := (Submodule.torsion ℤ G).toAddSubgroup
  have : Finite T := Nat.finite_of_card_ne_zero (hd.trans_ne (by decide))
  have he : ntors G 2 = T := by
    refine AddSubgroup.eq_of_le_of_card_ge ?_ (hd.trans hc.symm).le
    intro y hy
    exact (Submodule.mem_torsion_iff _).mpr
      ⟨⟨2, mem_nonZeroDivisors_of_ne_zero (by decide)⟩, by
        change (2 : ℤ) • y = _
        simpa [two_smul] using ntors.mem_iff.mp hy⟩
  exact ntors.mem_iff.mp (show x ∈ ntors G 2 by rw [he]; exact hx)

-- The second Kummer coordinate (class of x − 1 off the roots).
private def coord : s.E.pts M →+ Sq M :=
  (s.emr M).second.eval

private lemma coord_P (t : Intersection s M) :
    coord t.P = sc (t.α - 1) := by
  have hP : 2 • t.P ≠ 0 :=
    mt (s.er.two_aff ..).mp (pow_ne_zero _ ((map_ne_zero _).mpr s.b_ne_zero))
  have hx : P6.Star.x t.P = t.α := P6.Star.x_aff ..
  have hv : (s.emr M).second.a = 1 := map_one _
  exact (Root.eval_off _ hP).trans (by rw [hx, hv])

private lemma coord_tors (t : Intersection s M) (x : s.E.pts M)
    (hx : x ∈ Submodule.torsion ℤ (s.E.pts M)) :
    ∃ y : Sq K, Sq.map (algebraMap K M) y = coord x := by
  obtain ⟨z, -, rfl⟩ := s.er.lift_two _ (j := RingHom.id K) (algebraMap K M) rfl x
    (tors_two (s.er.card_two _) t.torsCount_EM x hx)
  exact ⟨_, s.er.second.map_eval _ z⟩

lemma primitive (t : Intersection s M) (x : s.E.pts M) :
    t.P - 2 • x ∉ Submodule.torsion ℤ (s.E.pts M) := by
  intro hx
  obtain ⟨y, hy⟩ := t.coord_tors _ hx
  rw [map_sub, coord_P, map_nsmul, Sq.two_nsmul, sub_zero] at hy
  obtain ⟨c⟩ := t.chart
  have same : Sq.map (c.v 1) (sc (t.α - 1)) = Sq.map (c.v 2) (sc (t.α - 1)) := by
    rw [← hy, Sq.map_map, Sq.map_map, c.v_comp, c.v_comp]
    rfl
  have := congr_arg Sq.sign same
  simp [Sq.sign_sc, c.v1.2.trans s.pos_b_lt_one, not_lt_of_ge c.v2.1.le] at this

lemma non_torsion (t : Intersection s M) :
    t.P ∉ Submodule.torsion ℤ (s.E.pts M) := by
  simpa using t.primitive 0

private lemma rank_low (t : Intersection s M) : 1 ≤ (s.EM M).rank := by
  have : Module.Finite ℤ (s.E.pts M) := s.E.fg _
  exact Fields.rank_pos (G := s.E.pts M) t.P t.non_torsion

lemma rankEM (t : Intersection s M) : (s.EM M).rank = 1 := by
  let := Places.canonical M
  exact ((s.emr M).tight 1 t.boundEM t.rank_low).1

lemma shaEM (t : Intersection s M) [Places M] :
    ∀ c : (s.EM M).Sha, 2 • c = 0 → c = 0 :=
  ((s.emr M).tight 1 t.boundEM t.rank_low).2

end Intersection

namespace BaseField
variable (s : BaseField K)

lemma rankE : s.E.rank = 0 := by
  obtain ⟨M, _, _, _, ⟨t⟩⟩ := s.intersection
  exact Fields.rank_down t t.non_torsion t.rankEM

lemma shaE [Places K] : ∀ c : s.E.Sha, 2 • c = 0 → c = 0 := by
  obtain ⟨M, _, _, _, ⟨t⟩⟩ := s.intersection
  let := Places.canonical M
  exact Fields.sha_down t t.shaEM

end BaseField

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface
