module
public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Wire
import OAI.NumberTheory.BSD.RADCOM.C11.Power.Power
import OAI.NumberTheory.BSD.RADCOM.C11.Graded.ColAmp
import OAI.NumberTheory.BSD.RADCOM.C11.Graded.ColOver
import OAI.NumberTheory.BSD.RADCOM.C11.Graded.EndpointV
import OAI.NumberTheory.BSD.RADCOM.C11.World.RawGroup
import OAI.NumberTheory.BSD.RADCOM.C11.World.PSDTest
import OAI.NumberTheory.BSD.RADCOM.C05.EI.Basic
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Intervals
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.EIOpt

/-!

Compress the plane to phase one and repeated binary probe vector at
every row. All raw, grading and limit controls needed for the corridor
hold in this compression.

Although compression does not necessarily commute with ultralimit,
the difference does not matter on diagrams built in the original limit:
regularity is preserved, degrees unchanged, and even the calls on
regular intervals are unaffected (Echo). Proof below via EI limit theory.
-/

noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.C11.Moment
open OAI.NumberTheory.HeckeWeil.AR Energy Sheet Filter
open scoped Topology

section EI
variable {B : Blocks} {v : Dims B}

theorem strike_good {M : Type*} [RankLat M] {d : Deg M (Form v)}
    {e} (h : d.EIGood e) {X} (hX : 0 ≤ X) : Strike (d.test X) := by
  intro x hx c hc
  let s : Side v Unit := (X, fun _ => c)
  have hs : 0 ≤ s := ⟨hX,fun _ => hc⟩
  have he : d.side (fun _ => OAI.NumberTheory.ShaFiniteness.indic x) s =
      ((d.test X).plus (fun z => c * len (z ⊓ x))) := by
    simp only [Deg.side, Deg.charges, s, pair_indic, Fintype.sum_unique, smul_eq_mul]
    simp_rw [inf_comm x, mul_comm _ c]
  rw [← he]
  have ho := h.isOpt (fun _ => h.adm_indic hx) hs
  exact ((h.side _ hs).isOpt_iff_ae.mp ho).mono fun _ ht => ⟨_,ht⟩


variable {w : Dims B} {ι : Type*} {u : Ultrafilter ι}
    {L : ι → Type*} [∀ i, RankLat (L i)] {M : Type*} [RankLat M]
    {d : ∀ i, Deg (L i) (Form v)} {e : ι → Euler v} {E : Euler v}

theorem compressNet (s : Subst v w) (h : Deg.EINet u d e E) :
    Deg.EINet u (fun i => (d i).map s.pull) (fun i => s.euler (e i)) (s.euler E) where
  net := by
    obtain ⟨_,hc⟩ := h.net
    exact ⟨_, hc.mono fun _ hi => hi.pull s⟩
  ei := h.ei.mono fun _ hi => hi.pull s
  tendsto := (s.euler.continuous_of_finiteDimensional.tendsto _).comp h.tendsto

theorem compressEcho [FreeUl u] (s : Subst v w) {C : RankCone u L M} {D}
    (h : Deg.EILimit C d D e E) {G}
    (hg : Deg.VRelax u C.Rep (fun i => (d i).map s.pull) G)
    {X} (hX : 0 ≤ X) :
    Echo ((D.map s.pull).test X) (G.test X) := by
  rw [Deg.pull_test]
  have reg {x} (hx : D.Reg x) : G.Reg x := by
    obtain ⟨_,h'⟩ := h.relax.upper hx
    exact (hg.lower h'.rep h'.ev
      ((s.pull.continuous_of_finiteDimensional.tendsto _).comp h'.lim)).1
  -- Both scalar degrees sit inside the same scalar relaxation.
  have hX' : ∀ᶠ _ in (u : Filter ι), 0 ≤ s.push X := .of_forall fun _ => s.push_nonneg hX
  let seq i := (d i).test (s.push X)
  let R := Deg.relax u C.Rep seq
  have lim : Deg.ELimit C seq R := (h.net.test tendsto_const_nhds hX').limit C
  have hd := h.test_subdegree tendsto_const_nhds hX' lim
  have hg' : (G.test X).Subdegree R := by
    refine Deg.EILimit.test_subdegree ⟨compressNet s h.toEINet, hg⟩ tendsto_const_nhds
      (.of_forall fun _ => hX) ?_
    simp only [Deg.pull_test]
    exact lim
  refine ⟨reg, fun hx => (hg'.eq (reg hx)).trans (hd.eq hx).symm, ?_⟩

  intro x y t b hx hy hle z hz hz'
  have hxy := hz.1.trans hz.2
  have eqn := h.test_H_restrict_charges_eq tendsto_const_nhds hX' lim
    (g := fun j : Empty => j.elim) (fun j => j.elim) (b := 0) le_rfl hx hy hxy
  simp only [Deg.charges_empty] at eqn
  rw [Deg.score, hg'.eq hz']
  calc
    _ ≤ (R.restrict (· ∈ Set.Icc x y)).H t := by
      refine le_csSup ⟨R.H t, ?_⟩ ⟨z, ⟨hg'.reg hz', hz⟩, rfl⟩
      rintro _ ⟨q,hq,rfl⟩
      exact lim.fin.feasible.score_le_H t hq.1
    _ ≤ b := by
      rw [← eqn]
      refine csSup_le ⟨_,x, ⟨hx, le_rfl, hxy⟩, rfl⟩ ?_
      rintro _ ⟨q,hq,rfl⟩
      exact hle q hq.2 hq.1

end EI

theorem echo_of_lat {C : Sheet} [C.Length] {X : C.Ob} {d e : Deg C.Cut ℝ}
    (hd : ∀ x, d.Reg x → x ≤ X.full)
    (h : Echo (d.comap (Subtype.val : X.Lat → C.Cut)) (e.comap Subtype.val)) :
    Echo d e where
  reg {x} hx := h.reg (x := ⟨x,hd x hx⟩) hx
  eq {x} hx := h.eq (x := ⟨x,hd x hx⟩) hx
  bound {x y _ _} hx hy le z hz rz :=
    h.bound (x := ⟨x,hd x hx⟩) (y := ⟨y,hd y hy⟩) hx hy
      (fun _ ge hr => le _ ⟨ge.1,ge.2⟩ hr) ⟨z,hz.2.trans (hd y hy)⟩ ⟨hz.1,hz.2⟩ rz

variable {β : Beta} (I : Type) [Fintype I] [DecidableEq I]
local notation "squash" => β.select (Prod.snd (α := I) (β := Fin 2))

theorem squashWord (e : β.Euler (Fin 2)) :
    (squash).euler (e.word I) = (Fintype.card I : ℝ) • e := by
  have eqn (i : I) : (β.select (Prod.mk i)).comp squash = Subst.id _ := by
    refine Subst.ext_vec fun _ x => ?_
    rw [Subst.vec_comp, Subst.vec_id]
    change (β.select (Prod.mk i)).act ((squash).act x) = x
    simp
  simp only [Euler.word, map_sum, ← Subst.euler_comp, eqn, Subst.euler_id, Finset.sum_const,
    Finset.card_univ, Nat.cast_smul_eq_nsmul]

variable {C : Sheet} [C.Tensor]
theorem squashAmp {W : C.Ob} (e : β.Euler (Fin 2)) (A : (W.word I).Col) :
    (squash).euler (e.amp I A) =
      (Nat.card A.I : ℝ) • (Fintype.card I : ℝ) • e := by
  rw [Euler.amp, map_smul, squashWord]

variable [Nonempty I] [C.Length] [C.Rectangle] [C.Linear KB]

theorem probeLaw {W : C.Ob} {p : Plane β W} (h : p.Law) {X} (hX : 0 ≤ X) :
    ((probe I p).test X).Law := by
  have eqn : (probe I p).test X = p.test 1 ((squash).push X) :=
    congrArg Chart.mk (funext fun _ => Deg.pull_test ..)
  rw [eqn]
  exact h.test 1 ((squash).push_nonneg hX)

variable [C.Ab] [C.Complete] [C.ProductLength] [C.Biexact]

theorem stageValid (s : Sample C β) (hs : s.Valid) (hg : s.Graded)
    (h : s.plane.WithEI s.e) : (stage I s).Valid where
  rank := Ob.word_rk_one hs.raw.rk I
  nonempty := by
    rcases isEmpty_or_nonempty s.chain.ι with hemp | hne
    · have hm := s.chain.telesc len
      rw [Finset.univ_eq_empty, Finset.sum_empty, len_bot] at hm
      change 0 = s.W.rk - 0 at hm
      simp [hs.raw.rk] at hm
    · exact inferInstanceAs (Nonempty (I → s.chain.ι))
  chain := order_spec _ (Fil.Chainable.power ⟨_,hg.fil⟩ I)
  grade := by
    let f := (squash).pull.comp (LinearMap.proj (φ := fun _ => β.Form (I × Fin 2)) (R := ℝ)
      (1 : I → UQuat))
    have hm := (hg.link_unc I).map f
    simp only [Pi.zero_apply, map_zero] at hm
    exact hm
  total A := by
    change (squash).pull ((s.plane.phase 1).d A) = 0
    rw [h.toLaw.phase_zero_total, map_zero]
  law _ := probeLaw I h.toLaw
  raw_ei A := by
    have hm := (h.ei 1 A).pull squash
    rw [squashAmp] at hm
    exact hm

  strike A X hX := by
    change Strike ((((s.raw.real β I).lat A).map (s.wordSubst 1).pull
      |>.map (squash).pull).test X)
    rw [Deg.pull_test, Deg.pull_test]
    exact strike_good (hs.raw.ei I A)
      ((s.wordSubst 1).push_nonneg ((squash).push_nonneg hX))

variable [UPTheory] {u : Ultrafilter ℕ} {D : Sheet}
  [D.Tensor] [D.Rectangle] [D.Length] [D.Complete]
  [D.Linear KB] [D.Linear ℂ]
  {F : (UP u (fun _ => C)).Map D} [F.PP] [F.Sym] [F.LengthPreserving]
  {S : Finset TBin} {s : ℕ → Sample C β} {w : Step F β}

theorem valid (hu : (u : Filter ℕ) ≤ atTop) (hs : Sample.ValidSeq u S s)
    (h : w.Valid s) : (corridor I s w).Valid where
  stage i := stageValid I (s i) (hs.valid i) (h.seq.graded i) (h.seq.plane.stage i)
  src := (h.link_unc.word I).src
  tgt := (h.link_unc.word I).tgt
  e_lim := h.seq.plane.tendsto_e.const_smul _
  tight A _ hA X hX := by
    let d i := ((s i).plane.phase 1).lat (A i)
    have eqn (i) :
        (((corridor I s w).s i).raw.lat (A i)).test X = (d i).test ((squash).push X) :=
      Deg.pull_test squash (d i) X
    simp only [eqn]
    have hn := h.seq.plane.net (fun _ => 1) hA
    have hn' := h.seq.plane.tight (fun _ => 1) hA
    have nn : ∀ᶠ _ in (u : Filter ℕ), 0 ≤ (squash).push X :=
      .of_forall fun _ => (squash).push_nonneg hX
    exact ⟨hn.net.test tendsto_const_nhds nn, hn'.test hn tendsto_const_nhds nn⟩

  net A n hA := by
    have hn := compressNet squash (h.seq.unc.net (fun _ => 1) hA)
    simp only [squashAmp, hA, map_smul, squashWord] at hn
    exact hn
  law _ := probeLaw I h.unc.toLaw
  echo {_ a A} ha {_} hr X hX := by
    have : FreeUl u := FreeUl.of_nat hu
    apply echo_of_lat (X := A.total)
    · exact fun _ hx => (probeLaw I h.unc.toLaw hX).le hx
    · have hn := h.seq.unc.net (fun _ => 1) (A := a)
        (fun i => Nat.card_congr ((Classical.choose ha) i).symm)
      have hd := ha.ends.vRelax_rankCone ((h.link_unc.phase 1).relax ha)
      exact compressEcho squash ⟨hn, hd⟩ (ha.ends.vRelax_rankCone hr) hX

omit [UPTheory] in
public theorem probe_theorem : ProbeTheorem where
  valid hu hs hw I _ _ _ := valid I hu hs hw

end OAI.NumberTheory.BSD.RADCOM.C11.Moment
