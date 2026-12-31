module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Keys
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Globe.Drum

/-! # Keys at a spot: opening a reading -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk


variable (D : Desk) [D.Cursor] [D.Supply] [D.Mobile] (i : ℕ)
variable {p : ℕ} [Fact p.Prime] (U : Spot p)

/-- Keys at a spot. -/
abbrev LocalKey := (D.orb i).subring U

theorem jet_plays (x a t) :
    Plays (D := D) (i := i) ((D.orb i).jet U x a t).val (D.seek (stamp (i,x) a) t) :=
  D.read_plays i x a t

theorem low_plays (x t) :
    Plays (D := D) (i := i) ((D.orb i).low U x t).val (D.cut (i,x) t) :=
  D.cut_plays i x t

theorem strip_plays (x l h) :
    Plays (D := D) (i := i) ((D.orb i).clip U x l h).val (D.strip (i,x) l h) :=
  D.clip_plays i x l h

variable {D i U}

theorem logp (p : ℕ) [Fact p.Prime] : 0 < Real.log p :=
  Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)

theorem debt_le {a : Intpt} {u} (ha : (U.lens 0).le a u) (hu : 0 ≤ u)
    {f} (hf : f ∈ U) :
    debt (a:K) f.globePin ≤ u*Real.log p := by
  rw [debt_apply]
  refine max_le ?_ (mul_nonneg hu (logp p).le)
  rw [neg_le,← neg_mul]
  exact (Real.log_exp _).ge.trans (Real.log_le_log (Real.exp_pos _) (ha.2 _ hf))

theorem debt_ge {a : Intpt} {u} (ha : (U.lens 0).ge a u) (hne : (a:K) ≠ 0)
    {f} (hf : f ∈ U) :
    u*Real.log p ≤ debt (a:K) f.globePin := by
  rw [debt_apply]
  refine le_max_of_le_left ?_
  rw [le_neg,← neg_mul]
  exact (Real.log_le_log (f.abv.pos hne) (ha _ hf)).trans_eq (Real.log_exp _)

variable (D i)

theorem opens {x l t a u} (h : FitsMark x l t) (ha : (U.lens 0).le a u) (hu : 0 ≤ u) :
    (D.orb i).Opens U x a l t u := by
  let r := place (i,x) ha.1 h.1 h.2.1
  have hw : r.total ≤ aperture x := (place.total ..).trans_le h.2.2
  have jp := D.jet_plays i U x a t
  have cp := D.low_plays i U x t
  have sp := D.strip_plays i U x l (l+t)
  have m := r.mark D hw
  have qn : (D.orb i).near U m.key ((l+t)*u) := by
    refine ⟨_,m.paid,fun f hf => ?_⟩
    rw [show r = place (i,x) ha.1 h.1 h.2.1 from rfl,place.fee,
      pairFare_comm a 0,pairFare,mul_assoc (l+t)]
    simpa [f.H_globePin] using mul_le_mul_of_nonneg_left
      (debt_le ha hu hf) (add_nonneg h.1 h.2.1)
  refine ⟨(show (D.orb i).S from m.key) * ((D.orb i).low U x t).val,qn.mul_left ((D.orb i).low U x t).prop,?_,?_⟩
  · refine ((m.plays.mul cp).mul (jp.mul sp)).eq sp (fun G v => ?_)
    let z := D.strip (i,x) l (l+t) G v.val
    change r.solve D G (D.cut (i,x) t G (D.seek (stamp (i,x) a) t G z)) = z
    rw [(cut_fix (x := (i,x))).mpr (D.seek_initial (stamp (i,x) a) t z)]
    exact r.solve_after_seek.trans (place.solve_strip D (i,x) ha.1 h.1 h.2.1 v.val)
  · refine ((jp.mul sp).mul (m.plays.mul cp)).eq cp (fun G v => ?_)
    let z := D.cut (i,x) t G v.val
    change D.seek _ t G (D.strip (i,x) l (l+t) G (r.solve D G z)) = z
    rw [place.strip_solve]
    exact r.seek_after_solve.trans (seek_fix.mpr (D.cut_initial ..))


section packing

/-- Ring-theoretic CRT: relations on each component and kernel detection. -/
private theorem pack_inverse {S : Type*} [Ring S] {ι : Type} [Fintype ι]
    {a : S} {r b : ι → S} (ha : a*a = a)
    (hp : ∀ j, a * b j = b j) (hr : ∀ j, r j * b j = r j)
    (ho : ∀ j k, j ≠ k → r j * b k = 0) (hb : ∀ j, b j * r j = b j)
    (detect : ∀ f : S, a*f = f → (∀ j, r j * f = 0) → f = 0) :
    Pack.Inverse a r b := by
  refine ⟨hp,hr,fun h => ho _ _ h,?_⟩
  simp_rw [hb]
  refine sub_eq_zero.mp (detect _ ?_ ?_)
  · rw [mul_sub,Finset.mul_sum,ha]
    simp_rw [← mul_assoc,hp]
  · intro j
    rw [mul_sub,Finset.mul_sum,Finset.sum_eq_single_of_mem j (Finset.mem_univ j),
      ← mul_assoc,hr,sub_self]
    intro k _ h; rw [← mul_assoc,ho j k h.symm,zero_mul]

omit [D.Cursor] [D.Supply] [D.Mobile] in
private theorem Plays.on {i} {a : D.keyboard i} {A : D.Pool} (h : Plays a A)
    {f g : D.keyboard i} (he : a*f = g) (G v) :
    A G (f.val G v).val = (g.val G v).val := by
  subst g
  exact (h G (f.val G v)).symm

variable {ι : Type} [Fintype ι] {c : ι → Intpt} {x : ℕ} {t : ℝ}

private theorem pack_detect (hc : Function.Injective c) (ht : 0 ≤ t)
    (f : D.LocalKey i U) (h : (D.orb i).low U x (Fintype.card ι*t) * f = f)
    (k : ∀ j, (D.orb i).jet U x (c j) t * f = 0) :
    f = 0 := by
  classical
  let a : D.keyboard i := f.val
  refine Subtype.ext (show a = 0 from Subtype.ext (funext fun G =>
    AddMonoidHom.ext fun v => Subtype.ext ?_))
  let z : D.Folio G := (a.val G v).val
  change z = 0
  have hlow : z ∈ D.initial (i,x) (Fintype.card ι*t) :=
    cut_fix.mp ((D.low_plays i U x _).on D (f := a) (g := a) (congrArg Subtype.val h) G v)
  refine Subtype.ext (joint_gap (Finset.univ.image c) (fun _ => t) (fun _ _ => ht)
    ?_ (show _ ∈ D.early _ _ from hlow) (D.hall_late _ z.prop) ?_)
  · simp [Finset.card_image_of_injective _ hc]
  · intro _ ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
    exact (seek_ker (v := z) (s := t) (p := stamp (i,x) (c j))).mp
      ((D.jet_plays i U x (c j) t).on D (f := a) (g := 0) (congrArg Subtype.val (k j)) G v)

theorem Orders.fee_le (r : Orders) (h : ∀ b ∈ r.S, (U.lens 0).unit (b-r.a))
    {f} (hf : f ∈ U) :
    r.fee f.globePin ≤ 0 := by
  simp only [fee,due,manyFare,Voice.add_apply,Voice.smul_apply,Voice.sum_apply,f.H_globePin,
    mul_zero,add_zero,zero_add]
  apply mul_nonpos_of_nonneg_of_nonpos r.nonneg
  refine Finset.sum_nonpos (fun b hb => ?_)
  simpa [pairFare,f.H_globePin] using debt_le (h b hb) le_rfl hf

theorem pack (hc : (U.lens 0).apart c) (ht : 0 ≤ t)
    (he : Fintype.card ι * t ≤ aperture x) :
    ∃ b, Pack.Inverse ((D.orb i).low U x (Fintype.card ι * t))
      (fun j => (D.orb i).jet U x (c j) t) b := by
  classical
  have inj : Function.Injective c :=
    fun _ _ h => by_contradiction fun ne => (hc ne).1 (sub_eq_zero.mpr h)
  let S := Finset.univ.image c
  have mem (j) : c j ∈ S := Finset.mem_image_of_mem c (Finset.mem_univ _)
  let r (j : ι) : Orders :=
    ⟨(i,x),c j,S.erase (c j),Finset.notMem_erase _ _,t,t,ht,ht⟩
  have tot (j) : (r j).total = Fintype.card ι * t := by
    have he' : (r j).S.card + 1 = Fintype.card ι :=
      (Finset.card_erase_add_one (mem j)).trans (Finset.card_image_of_injective _ inj)
    change t + _ * t = _
    rw [← he']; push_cast; ring
  have m (j) : Mark i ((r j).solve D) (r j).fee :=
    (r j).mark D ((tot j).trans_le he)
  have cheap (j) : (D.orb i).near U (m j).key 0 := by
    refine ⟨_,(m j).paid,fun f hf => ?_⟩
    rw [zero_mul]
    refine (r j).fee_le (fun _ hb => ?_) hf
    obtain ⟨hne,hb⟩ := Finset.mem_erase.mp hb
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hb
    exact hc (ne_of_apply_ne _ hne)
  have ap := D.low_plays i U x (Fintype.card ι * t)
  have rp := fun j => D.jet_plays i U x (c j) t
  have bp := fun j => (m j).plays
  refine ⟨fun j => ⟨_,cheap j⟩,pack_inverse ?_ ?_ ?_ ?_ ?_ (D.pack_detect i inj ht)⟩
  · exact Subtype.ext ((ap.mul ap).eq ap fun _ v => cut_fix.mpr (D.cut_initial _ _ v.val))
  · intro j
    refine Subtype.ext ((ap.mul (bp j)).eq (bp j) fun _ v =>
      cut_fix.mpr (D.initial_mono _ (tot j).le ((r j).target_solve D v.val).1))
  · intro j
    exact Subtype.ext (((rp j).mul (bp j)).eq (rp j) fun _ _ => (r j).seek_after_solve)
  · intro j k hj
    refine Subtype.ext (((rp j).mul (bp k)).eq Plays.zero ?_)
    exact fun _ v => seek_ker.mpr (((r k).mem.mp ((r k).target_solve D v.val)).2 (c j)
      (Finset.mem_erase.mpr ⟨inj.ne hj,mem j⟩))
  · intro j
    exact Subtype.ext (((bp j).mul (rp j)).eq (bp j) fun _ _ => (r j).solve_after_seek)

end packing

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local
