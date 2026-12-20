module
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Flat
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Theory
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkArr
import OAI.NumberTheory.BSD.RADCOM.C03.Iteration.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Admissible
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.PackProof.Base
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.FubiniLimit
import OAI.NumberTheory.BSD.RADCOM.DepChoice

/-!

The key price argument: actual price witnesses for flat packs split
with their actual prices converging. Conversely actual price witnesses
at inner stages can be glued, provided the prices are bounded below.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Diag.Pack
open Sheet Coh Filter Topology
universe u v w

variable [UPTheory]
variable {ι : Type u} {κ : ι → Type v} {Ω : Type w}
  [Small.{1} ι] [∀ i, Small.{1} (κ i)] [Small.{1} Ω]
  {U : Ultrafilter ι} {S : ∀ i, Ultrafilter (κ i)} {z : ∀ i, κ i → Ω}
  {W V : Coh} [W.Here] [V.Here] {X : ι → Coh} {D : Coh}
  {F : W.Strong V}
  {K : ∀ i, Joint (S i) V (X i)}
  {L : Limit U X D}
  {N : Joint (fubiniOn U S z) V D}
  {ν : Limit.Flatten z (fun _ => V) K L N}
  {P P' : ∀ i, Pack F (K i)} {m m' : L.g.UPLink} {Q Q' : Pack F N}

namespace Taut

theorem pass (h : Taut ν P m Q) : L.Pass (fun i => (P i).tgt) m Q.tgt := by
  refine (h.glue.pass_iff ?_).mp Q.b.pass
  filter_upwards [h.src] with i hi
  exact (P i).b.pass.congr (hi.mono fun _ => Eq.symm)

theorem nl_pf (h : Taut ν P m Q) (hn : ∀ᶠ i in U, (P i).NL) : Q.NL := by
  constructor
  rw [fubiniOn.eventually]
  filter_upwards [h.src,h.n,hn] with i hs he hi
  filter_upwards [hs,he,hi.eq] with j s n e
  rw [s,n,e]

theorem zero : Taut ν (P := (0 : ∀ i, Pack F (K i))) 0 0 :=
  ⟨.of_forall fun _ => .of_forall fun _ => rfl, .of_forall fun _ => .of_forall fun _ => rfl,
    ν.glue_zero⟩

theorem one : Taut ν (1 : ∀ i, Pack F (K i)) 1 1 :=
  ⟨.of_forall fun _ => .of_forall fun _ => rfl, .of_forall fun _ => .of_forall fun _ => rfl,
    ν.glue_one⟩

theorem plus (h : Taut ν P m Q) (k : Taut ν P' m' Q') :
    Taut ν (P + P') (m.plus m') (Q + Q') := by
  refine ⟨?_, ?_, h.glue.plus k.glue⟩
  · filter_upwards [h.n,k.n] with i a b
    filter_upwards [a,b] with j e f using congrArg₂ (· ⊞ ·) e f
  · filter_upwards [h.src,k.src] with i a b
    filter_upwards [a,b] with j e f using congrArg₂ (· ⊞ ·) e f

theorem mul (h : Taut ν P m Q) (k : Taut ν P' m' Q') :
    Taut ν (P * P') (m * m') (Q * Q') := by
  refine ⟨?_, ?_, h.glue.mul k.glue⟩
  · filter_upwards [h.n,k.n] with i a b
    filter_upwards [a,b] with j e f using congrArg₂ (· * ·) e f
  · filter_upwards [h.src,k.src] with i a b
    filter_upwards [a,b] with j e f using congrArg₂ (· * ·) e f

variable {x : D.G.Cut} {r : ℝ}

/-- Split an actual quote with equality of prices in the limit. -/
theorem unquote_flat (h : Taut ν P m Q) {xs} (q : Q.Quote xs x r) :
    ∃ y c, m.Cut y x ∧
      (∀ᶠ i in U, (P i).Quote (fun j => xs (z i j)) (y i) (c i)) ∧ Tendsto c U (𝓝 r) := by
  obtain ⟨c,hc,lim⟩ := fubiniOn.tendsto_inner q.lim
  let y (i : ι) := (P i).g.cut (fun j => F.g.cut (xs (z i j)))
  have cut : ∀ᶠ i in U, (P i).g.Cut (fun j => F.g.cut (xs (z i j))) (y i) := by
    filter_upwards [fubiniOn.eventually.mp q.cut.host, h.glue.src] with i a b
    apply (P i).g.cut_self
    filter_upwards [a,b] with j a b
    exact b ▸ a
  refine ⟨y,c, (h.glue.cut_iff (d := fun ω => F.g.cut (xs ω)) cut).mp q.cut, ?_, lim⟩
  filter_upwards [hc,cut,fubiniOn.eventually.mp q.clear,fubiniOn.eventually.mp q.reg,h.src,h.n]
    with i hc cut cl reg hs hn
  refine ⟨?_, ?_, cut, hc.congr' ?_⟩
  · filter_upwards [cl,hn] with j a b using b ▸ a
  · filter_upwards [reg,hs] with j a b using b ▸ a
  · filter_upwards [hs] with j e
    rw [e]

theorem price_split (h : Taut ν P m Q) (hx : Q.Price x r) :
    ∃ y c, m.Cut y x ∧ (∀ᶠ i in U, (P i).Price (y i) (c i)) ∧ Tendsto c U (𝓝 r) := by
  obtain ⟨_,_,q,le⟩ := hx.exists_quote
  obtain ⟨y,c,cut,ev,lim⟩ := h.unquote_flat q
  exact ⟨y, fun i => min r (c i), cut,
    ev.mono fun _ hi => hi.price.mono (min_le_right _ _),
    by simpa only [min_eq_left le] using (tendsto_const_nhds (x := r)).min lim⟩

theorem price (h : Taut ν P m Q) {y c}
    (cut : m.Cut y x) (price : ∀ᶠ i in U, (P i).Price (y i) (c i)) (lim : Tendsto c U (𝓝 r)) :
    Q.Price x r := by
  obtain ⟨ys,hy⟩ := (price.mono fun _ hi => hi.exists_quote).depChoice
  obtain ⟨xs,hx⟩ := ν.inj.extend (X := fun _ => W.G.Cut) ys
  have ev : ∀ᶠ i in U, ∃ s, (P i).Quote (fun j => xs (z i j)) (y i) s ∧ c i ≤ s := by
    filter_upwards [hy] with i hi
    exact (funext (hx i) : (fun j => xs (z i j)) = ys i) ▸ hi
  have cut' := (h.glue.cut_iff (d := fun ω => F.g.cut (xs ω))
    (ev.mono fun _ hi => hi.choose_spec.1.cut)).mpr cut
  have lower (b : ℝ) (hb : b < r) :
      ∀ᶠ ω in fubiniOn U S z, b ≤ V.deg (Q.src ω) (F.g.cut (xs ω)) := by
    rw [fubiniOn.eventually]
    filter_upwards [ev,h.src,lim.eventually (lt_mem_nhds hb)] with i hi hs hlt
    obtain ⟨s,q,le⟩ := hi
    filter_upwards [hs, q.lim.eventually (lt_mem_nhds (lt_of_lt_of_le hlt le))] with j e lt
    rw [e]
    exact le_of_lt lt
  have cl : ∀ᶠ ω in fubiniOn U S z, W.Clear (Q.n ω) (xs ω) := by
    rw [fubiniOn.eventually]
    filter_upwards [ev,h.n] with i hi hn
    filter_upwards [hi.choose_spec.1.clear,hn] with j hj e using e ▸ hj
  have reg : ∀ᶠ ω in fubiniOn U S z, V.Reg (Q.src ω) (F.g.cut (xs ω)) := by
    rw [fubiniOn.eventually]
    filter_upwards [ev,h.src] with i hi hs
    filter_upwards [hi.choose_spec.1.reg,hs] with j hj e using e ▸ hj
  obtain ⟨_,q⟩ := exists_quote_of_bound (P := Q) cl reg cut' (lower _ (sub_one_lt _))
  exact q.price.mono (le_of_forall_lt_imp_le_of_dense
    (fun b hb => ge_of_tendsto q.lim (lower b hb)))

theorem flat_pf [D.Here] [Family F N] (h : Taut ν P m Q) : Flat ν P m Q :=
  ⟨h.pass, Q, h, Same.refl Q⟩

end Taut

section
variable [∀ i, (X i).Here] [∀ i, Family F (K i)]
variable (ν)

theorem taut_flatten_pf (mid : ∀ᶠ i in U, (P i).base = m.src i)
    (adm : Adm U X (fun i => (P i).tgt)) :
    Taut ν P m (flatten ν P m) := by
  apply Classical.epsilon_spec
  obtain ⟨_,hp⟩ := L.passLaw.exists_pass adm m mid
  obtain ⟨c,hc⟩ := ν.exists_bflat (fun i => (P i).b) ⟨_,_,_,hp⟩ (.of_forall fun _ => rfl)
  obtain ⟨n,hn⟩ := ν.inj.extend (X := fun _ => W.C.Ob) (fun i => (P i).n)
  have fit : Fit F (fubiniOn U S z) n c.src := by
    apply Fit.of_ae
    rw [fubiniOn.eventually]
    filter_upwards [hc.src] with i hs
    filter_upwards [(P i).ae, hs] with j hj e
    rw [hn,e]
    exact hj
  exact ⟨⟨c,n,fit⟩, .of_forall (fun i => .of_forall (hn i)), hc.src, hc.glue⟩


theorem taut_flatten_of_pass {A} (hp : L.Pass (fun i => (P i).tgt) m A) :
    Taut ν P m (flatten ν P m) :=
  taut_flatten_pf ν (L.passLaw.typed hp).2.1 (L.passLaw.typed hp).1

public theorem intro_pf [D.Here]
    (fam : Limit.Flatten z (fun _ => V) K L N → Family F N) :
    Flat.Intro F K L N where
  taut_flatten ν _ _ := taut_flatten_pf ν
  flat_flatten ν _ _ hm ha :=
    have := fam ν
    (taut_flatten_pf ν hm ha).flat_pf
  flatten_pass ν _ _ _ hp :=
    have := fam ν
    have t := taut_flatten_of_pass ν hp
    ⟨t.flat_pf, t.pass.unique hp⟩
  flatten_nl ν P m hn hm := by
    have := fam ν
    have adm : Adm U X (fun i => (P i).tgt) :=
      Adm.of_neutral (hn.mono fun _ hi => hi.neutral)
        (m.fits.congr (hm.mono fun _ hi => hi.symm))
    have t := taut_flatten_pf ν hm adm
    exact ⟨t.flat_pf,t.nl_pf hn⟩

end

variable [D.Here] [Family F N]
variable {x : D.G.Cut} {r : ℝ}

namespace Flat

theorem plus_pf (h : Flat ν P m Q) (k : Flat ν P' m' Q') :
    Flat ν (P + P') (m.plus m') (Q + Q') :=
  let ⟨_,t,s⟩ := h.exact
  let ⟨_,t',s'⟩ := k.exact
  ⟨L.passLaw.pass_plus h.pass k.pass, _, t.plus t', s.plus s'⟩

theorem mul_pf (h : Flat ν P m Q) (k : Flat ν P' m' Q') :
    Flat ν (P * P') (m * m') (Q * Q') :=
  let ⟨_,t,s⟩ := h.exact
  let ⟨_,t',s'⟩ := k.exact
  ⟨L.passLaw.pass_mul h.pass k.pass, _, t.mul t', s.mul s'⟩

theorem price_pf {y c} (h : Flat ν P m Q) (cut : m.Cut y x)
    (price : ∀ᶠ i in U, (P i).Price (y i) (c i)) (lim : Tendsto c U (𝓝 r)) :
    Q.Price x r :=
  let ⟨_,t,s⟩ := h.exact
  s.price (t.price cut price lim)

theorem price_split (h : Flat ν P m Q) (hx : Q.Price x r) :
    ∃ y c, m.Cut y x ∧ (∀ᶠ i in U, (P i).Price (y i) (c i)) ∧ Tendsto c U (𝓝 r) :=
  let ⟨_,t,s⟩ := h.exact
  t.price_split (s.symm.price hx)

variable [∀ i, (X i).Here] [∀ i, Family F (K i)]

theorem nl_wit_iff_pf (h : Flat ν P m Q) (hn : ∀ᶠ i in U, (P i).NL) :
    Q.Wit x ↔ ∃ y, m.Cut y x ∧ (∀ᶠ i in U, (P i).Wit (y i)) := by
  constructor
  · intro hx
    obtain ⟨y,_,cut,ev,-⟩ := h.price_split hx.price
    refine ⟨y,cut,?_⟩
    filter_upwards [hn,ev] with i hi price
    obtain ⟨_,_,q,-⟩ := price.exists_quote
    exact hi.wit_of_cut q.cut q.clear
  · rintro ⟨y,cut,ev⟩
    obtain ⟨_,t,s⟩ := h.exact
    apply s.wit
    apply (t.nl_pf hn).wit_iff_price.mpr
    refine t.price cut ?_ tendsto_const_nhds
    filter_upwards [hn,ev] with i hi hx using hi.wit_iff_price.mp hx

theorem graph_pf {f g} (h : Flat ν P m Q) (k : Flat ν P' m' Q')
    (a : m.Arr m' f g)
    (ev : ∀ᶠ i in U, (P i).Graph (P' i) (f i)) : Q.Graph Q' g := by
  rw [Graph.price_iff, h.base, k.base]
  exact ⟨a.on, (h.plus_pf k).price_pf a.graph
    (ev.mono fun _ hi => (Graph.price_iff.mp hi).2) h.link.d⟩

theorem same_of (h : Flat ν P m Q) (k : Flat ν P' m Q')
    (ev : ∀ᶠ i in U, (P i).Same (P' i)) : Q.Same Q' := by
  refine ⟨h.pass.eq_of k.pass (ev.mono fun _ hi => hi.eq), ?_⟩
  rw [h.base]
  exact h.graph_pf k (.id_of m (h.mid.mono fun _ hi => hi.symm)) (ev.mono fun _ hi => hi.graph)

theorem congr_pf (h : Flat ν P m Q)
    (ev : ∀ᶠ i in U, (P i).Same (P' i)) (s : Q.Same Q') : Flat ν P' m Q' := by
  have hp := h.pass.congr (ev.mono fun _ hi => hi.eq)
  have t := taut_flatten_of_pass ν hp
  exact ⟨s.eq ▸ hp, _, t, (h.same_of t.flat_pf ev).symm.trans s⟩

public theorem laws_pf : Flat.Laws F ν where
  flat h := h.flat_pf
  nl h := h.nl_pf
  zero := Taut.zero.flat_pf
  one := Taut.one.flat_pf
  plus h := h.plus_pf
  mul h := h.mul_pf
  unique h k := h.same_of k (.of_forall fun _ => Same.refl _)
  congr h := h.congr_pf
  price_iff h := ⟨h.price_split, fun ⟨_,_,cut,ev,lim⟩ => h.price_pf cut ev lim⟩
  price h := h.price_pf
  wit h recov ev := ⟨h.price_pf recov.cut (ev.mono fun _ hi => hi.price) recov.lim⟩
  nl_wit_iff h := h.nl_wit_iff_pf
  graph h := h.graph_pf
  arr h k a ev := ⟨a.on,h.graph_pf k a.eta (ev.mono fun _ hi => hi.graph)⟩

end Flat

end OAI.NumberTheory.BSD.RADCOM.Diag.Pack
