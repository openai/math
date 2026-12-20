module
public import OAI.NumberTheory.BSD.RADCOM.Hub.Ink.Language
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Defs
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Admissible
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Relax
import OAI.NumberTheory.BSD.RADCOM.C09.Relax.Pressure
import OAI.NumberTheory.BSD.RADCOM.Hub.Spect.Limit
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkArr

/-!
# Compactness of page diagrams

Take the unrestricted limit. Letters admissible by construction;
choose anchors and expression links by evaluation, thus transporting
wires as well. Limit marks pass the profile bounds by pin-cost convergence,
hence again a page. All tests pass, including pressures and spectator
bounds, proving finite character of consistency.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Ink
open Log Sheet Sheet.Map Filter Topology
variable {X : Type 1}

section
variable {ι : Type 1} [UPTheory] {U : Ultrafilter ι}
  {W : ι → Coh} {V : Coh} (R : ∀ i, Page (W i) X)
  (L : Ultra U W V)

/-- Limit anchors with coherent expression links. -/
structure Stage where
  A : V.Anchors (Letter X)
  l : Host X → L.g.UPLink
  pass (x) : L.Pass (fun i => (R i).A.bun x) (l x) (A.bun x)
  src (x i) : (l x).src i = (R i).A.host x
  plus (x y) : l (x ⊞ y) = (l x).plus (l y)
  mul (x y) : l (x*y) = l x * l y

omit [UPTheory] in
theorem letter_adm (p : Letter X) :
    Adm U W (fun i => (R i).A.val p) := by
  refine ⟨.of_forall (fun i => (R i).A.ok _), ?_⟩
  have : ∀ᶠ i in U, (W i).slope ((R i).A.val p) = 0 ∨
      (W i).slope ((R i).A.val p) = p.2 :=
    .of_forall fun i => (R i).law _
  rcases Ultrafilter.eventually_or.mp this with h|h
  · exact (SLaw.UI.const 0 _).congr (EventuallyEq.symm h)
  · exact (SLaw.UI.const p.2 _).congr (EventuallyEq.symm h)

theorem has_stage [∀ i, (W i).Core] : Nonempty (Stage R L) := by
  let a (p) := L.bLink (letter_adm R p)
  let A : V.Anchors (Letter X) :=
    ⟨fun p => (a p).tgt, fun p => (a p).bundle_tgt⟩
  let : HasPlus L.g.UPLink := ⟨UPLink.plus⟩
  let l (x : Host X) := x.eval (fun p => (a p).g)
  have lp x y : l (x ⊞ y) = (l x).plus (l y) := Expr.eval_plus ..
  have lm x y : l (x*y) = l x * l y := Expr.eval_mul ..
  refine ⟨⟨A,l,?_,?_,lp,lm⟩⟩
  · intro x
    induction x with
    | atom p => exact (a p).pass
    | zero => exact L.passLaw.pass_zero
    | one => exact L.passLaw.pass_one
    | plus x y h k =>
      simpa only [lp,Anchors.bun_plus] using L.passLaw.pass_plus h k
    | mul x y h k =>
      simp only [lm,Anchors.bun_mul]
      exact L.passLaw.pass_mul h k
  · intro x i
    induction x using Expr.induction
    case atom => rfl
    case zero => exact (R i).A.host_zero.symm
    case one => exact (R i).A.host_one.symm
    case plus => simp [*, Anchors.host_plus]
    case mul => simp [*, Anchors.host_mul]

namespace Stage
variable {R L} (S : Stage R L)

def blink (x : Host X) : L.BLink := ⟨_, _, _, S.pass x⟩

theorem tgt (x) : (S.l x).tgt = S.A.host x :=
  (S.blink x).eta_tgt.symm

theorem arr [∀ i, (W i).Core] [V.Core] {x y} (f : OAI.NumberTheory.BSD.RADCOM.Log.Hom x y) :
    (S.l x).Arr (S.l y) (fun i => (R i).A.arr f) (S.A.arr f) := by
  induction f <;>
    simp only [Anchors.arr_eq, Hom.eval_id, Hom.eval_zero', Hom.eval_fst, Hom.eval_snd,
      Hom.eval_inl, Hom.eval_inr, Hom.eval_swap, Hom.eval_add, Hom.eval_neg, Hom.eval_comp,
      Hom.eval_mul, ← Anchors.host_eq] at *
  case add h k => exact h.add k
  case neg h => exact h.neg
  case comp h k => exact h.comp k
  case mul h k => rw [S.mul,S.mul]; exact h.mul k
  all_goals simp only [← S.tgt, ← S.src, S.plus, S.mul]
  case id => exact UPLink.Arr.id _
  case zero => exact UPLink.Arr.zero ..
  case fst => exact UPLink.Arr.fst ..
  case snd => exact UPLink.Arr.snd ..
  case inl => exact UPLink.Arr.inl ..
  case inr => exact UPLink.Arr.inr ..
  case swap => exact UPLink.Arr.swap ..

def mark (x : Host X) (a : Label X) : V.G.Cut :=
  (S.l x).cut (fun i => (R i).mark x a)

theorem linked (x a) : (S.l x).Cut (fun i => (R i).mark x a) (S.mark x a) :=
  (S.l x).cut_self (.of_forall fun i => by rw [S.src]; exact (R i).le ..)

theorem top (x) : (S.l x).Cut (fun i => (R i).A.top x) (S.A.top x) := by
  simpa only [S.src,S.tgt] using UPLink.Cut.full (S.l x)

variable [L.BundleLaws]

def page : Page V X where
  A := S.A
  law p := by
    have hs : IsClosed ({0,p.2} : Set SLaw) :=
      ((Set.finite_singleton _).insert _).isClosed
    exact hs.mem_of_tendsto (S.blink (.atom p)).slope (.of_forall fun i => (R i).law p)
  mark := S.mark
  le x a := by
    simpa only [S.tgt] using (S.linked x a).le_full
  top x :=
    (S.linked x .top).unique (by simpa only [Page.top] using S.top x)
  bot x :=
    (S.linked x .bot).unique (by simp only [Page.bot]; exact UPLink.Cut.bot _)
  growth x j b ε hε t ht :=
    le_of_tendsto ((S.blink x).relaxed.tendsto_pinCost
      (S.linked x (.slot j b)) tendsto_const_nhds tendsto_const_nhds)
      (.of_forall fun i => (R i).growth x j b ε hε t ht)

theorem holds [∀ i, (W i).Core] [V.Core] (d : Test X)
    (h : ∀ᶠ i in U, (R i).Holds d) : S.page.Holds d := by
  cases d <;> simp only [Page.Holds] at *
  case gap x a b _ =>
    exact tendsto_nhds_unique ((S.linked x a).gap (S.linked x b))
      (tendsto_const_nhds.congr' (EventuallyEq.symm h))
  case sup x a b c =>
    exact (((S.linked x a).sup (S.linked x b)).congr h).unique (S.linked x c)
  case inf x a b c =>
    exact (((S.linked x a).inf (S.linked x b)).congr h).unique (S.linked x c)
  case map w a b =>
    exact (((S.arr w.hom).map (S.linked _ a)).congr h).unique (S.linked _ b)
  case comap w a b =>
    exact (((S.arr w.hom).comap (S.linked _ b)).congr h).unique (S.linked _ a)
  case right x y a b =>
    have k := ((S.linked x a).mul (S.top y)).congr h
    rw [← S.mul] at k
    exact k.unique (S.linked _ b)
  case pressure x n w K t r =>
    have p : Pens.Pass U (S.l x).Cut
        (fun i => ⟨w, (R i).mark x ∘ K⟩) ⟨w, S.mark x ∘ K⟩ :=
      ⟨fun _ => tendsto_const_nhds, fun j => S.linked x (K j)⟩
    exact ⟨h.exists.choose_spec.1,
      tendsto_nhds_unique ((S.blink x).relaxed.tendsto_P p tendsto_const_nhds)
        (tendsto_const_nhds.congr' (h.mono fun _ hi => hi.2.symm))⟩
  case spect x y a n K K' r =>
    have d := S.linked (x*y) a
    rw [S.mul] at d
    simpa only [S.tgt,page] using SpectBound.limit
      (K := fun i => (R i).mark x ∘ K) (k := S.mark x ∘ K)
      (K' := fun i => (R i).mark x ∘ K') (k' := S.mark x ∘ K')
      (S.l x) (S.l y) d (fun j => S.linked x (K j)) (fun j => S.linked x (K' j))
      (r := r) tendsto_const_nhds (by simpa only [S.src] using h)

end Stage
end

public theorem provideCompactness [UPTheory] [Limit.Theory.{1}] :
    PageCompactness where
  consistent {X D} h := by
    classical
    let ι := Finset (Test X) × ℕ
    let U : Ultrafilter ι := Ultrafilter.of atTop
    have hU : (U : Filter ι) ≤ atTop := Ultrafilter.of_le _
    have : FreeUl U := by
      refine ⟨Prod.snd,tendsto_atTop.mpr fun n => ?_⟩
      filter_upwards [(eventually_ge_atTop ((∅,n) : ι)).filter_mono hU] with i hi using hi.2
    choose W c R hR using fun i : ι => h (D ∩ (i.1 : Set _))
      Set.inter_subset_left (i.1.finite_toSet.subset Set.inter_subset_right)
    obtain ⟨V,d,⟨L⟩⟩ := Limit.Theory.exists_limit U W
    obtain ⟨S⟩ := has_stage R L.toUltra
    refine ⟨V,d,S.page,fun x hx => S.holds x ?_⟩
    filter_upwards [(eventually_ge_atTop (({x},0) : ι)).filter_mono hU] with i hi
    exact hR i ⟨hx,hi.1 (Finset.mem_singleton_self _)⟩

end OAI.NumberTheory.BSD.RADCOM.Coh.Ink
