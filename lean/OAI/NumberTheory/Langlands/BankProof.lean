module

public import OAI.NumberTheory.Langlands.BankAPI
public import OAI.NumberTheory.Langlands.Price.LinearDisk.LinearAPI
import OAI.NumberTheory.Langlands.NetExit
import OAI.NumberTheory.Langlands.NetGlaze
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.Price.Compare
import OAI.NumberTheory.Langlands.NetLink
import OAI.NumberTheory.Langlands.BUP.UltraPass
import OAI.NumberTheory.Langlands.DProduct
import OAI.NumberTheory.Langlands.PriceCuts

/-!
# Products and projection at the squeezed ports

At the approximants all frames (on both factors and the output)
are squeezed at the same rate. Thus we have series product
compatibility and the product engine applies.

Linearity of log scales since at zero frames the net action
preserves multiplication as well.
Projection uses the NetGlaze criterion by passing through a partially
squeezed delay; the charge behavior is elementary via the affine
formula and conjugation on zero-frame labels.

This completes the bank API.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe

open DG CategoryTheory Filter Topology Price Fock

namespace Port

variable {I : Type} {U : UFrame I}
  {A B T : TriCat.{0}} {P : Price A} {Q : Price B} {R : Price T}
  {C D E : DGCat.{0}} [Stable C] [Stable D] [Stable E]
  {p : Port U P C} {q : Port U Q D} {r : Port U R E}
  {f} (h : p.series.Product q.series r.series (fun _ => f))

include h

lemma IsMap₂.raw {F} (i : p.IsMap₂ q r f F) {x X y Y}
    (a : p.K.RawRep x X) (b : q.K.RawRep y Y) :
    r.K.RawRep (fun j => (f.obj (x j)).obj (y j)) ((F.obj X).obj Y) := by
  have z := h.bulk a.bulk b.bulk
  obtain ⟨e⟩ := i ⟨_,a.bulk⟩ ⟨_,b.bulk⟩ z
  exact ⟨z,⟨e.symm ≪≫ (F.mapIso a.rep.some).app _ ≪≫ (F.obj X).mapIso b.rep.some⟩⟩

end Port

namespace Net

variable {α I : Type} {U : UFrame I}
  {L : α → Dial} {s t u : Finset α}
  {C D E : Finset α → DGCat.{0}}
  [∀ s, Stable (C s)] [∀ s, Stable (D s)] [∀ s, Stable (E s)]
  {m : Net L C} {n : Net L D} {o : Net L E}
  {P : Val (C ∅)} {Q : Val (D ∅)} {R : Val (E ∅)}
  {p : Port U P.1 (C s)} {q : Port U Q.1 (D t)} {r : Port U R.1 (E u)}

lemma AtPort.limit_raw (a : m.AtPort P s p) {x X} (hx : p.K.RawRep x X)
    {W k} (h : P.1.Reading W k) :
    Tendsto (fun i => m.lin s 0 (fun Y => (W Y : ℂ)) (x i)) U.f (𝓝 (p.log W X : ℂ)) := by
  rw [← (a.reading h).charge.iso hx.rep.some]
  exact a.limit h ⟨x,hx.bulk⟩

variable [FrontAPI] [BUP.Law] [U.CI]

lemma AtPort.charge_raw (a : m.AtPort P s p) {x X} (hx : p.K.RawRep x X) :
    Tendsto (fun i => m.lin s 0 P.1.Z (x i)) U.f (𝓝 (p.price.Z X)) :=
  (hx.tendsto_charge p.matchesSeries).congr fun _ => tide_charge a.snug _

lemma Tensor.tensors_at {F} (h : m.Tensor n o P Q R F) (e : Cut s t u)
    (a : m.AtPort P s p) (b : n.AtPort Q t q) (c : o.AtPort R u r) :
    p.Tensors q r (F (.lunit ∅)) (F e) := by
  have prod : p.series.Product q.series r.series (fun _ => F e) := by
    refine .of_forall (fun _ X Y Z ε he => ?_)
    obtain ⟨x,hx,ax,bx,cx⟩ := (eventually_mem_nhdsWithin.and
      (((a.snug.mass X).eventually_le_const (lt_add_of_pos_right _ he)).and
        (((b.snug.mass Y).eventually_le_const (lt_add_of_pos_right _ he)).and
          ((c.snug.mass Z).eventually_le_const (lt_add_of_pos_right _ he)) ))).exists
    exact ⟨_,_,_, h.product e (z := fun _ => pole x) (fun _ _ => hx),
      ⟨a.snug.fits hx,ax⟩, ⟨b.snug.fits hx,bx⟩, c.snug.fits hx,cx⟩
  constructor
  · exact fun hx hy => prod.bulk hx hy
  · intro _ _ hx hy z
    exact z.elim (fun n => prod.neg_left n hy) (fun n => prod.neg_right hx n)
  · intro G i l rr
    exact BUP.product_of_rep p.matchesSeries q.matchesSeries r.matchesSeries G prod l rr
      (fun hx hy => i.raw prod hx hy)
  · intro G W V k k' passive i w v j X Y
    have mul := h.lin_mul P.1.isCharge w.cast_charge v.cast_charge
      (fun X Y => by
        dsimp only
        rw [j X Y, Complex.ofReal_mul,
          show ((P.1.Z X).re : ℂ) = P.1.Z X from Complex.ext rfl (passive X).symm])
      e 0
    obtain ⟨x,hx⟩ := p.matchesSeries.exists_rawRep X
    obtain ⟨y,hy⟩ := q.matchesSeries.exists_rawRep Y
    have eq := tendsto_nhds_unique (c.limit_raw (i.raw prod hx hy) v)
      (((a.charge_raw hx).mul (b.limit_raw hy w)).congr fun _ => (mul _ _).symm)
    simpa only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero]
      using congrArg Complex.re eq

end Net
end OAI.NumberTheory.Langlands.Probe

namespace OAI.NumberTheory.Langlands

open DG CategoryTheory Filter Topology Price

namespace DelayedPrice.Snug

variable {A B : TriCat.{0}} {d : DelayedPrice A} {e : DelayedPrice B}
    {p : ℝ → Price A} {q : ℝ → Price B}

/-- A common approach produces joint moves. -/
lemma moves (h : d.Snug p) (g : e.Snug q) {F : A ⥤ B} (ex : TriCat.Exact F)
    {δ k} (a : ∀ᶠ x in 𝓝[>] 0, (p x).Sends (q x) F δ ∧
      ∀ X, (q x).mass (F.obj X) ≤ k * (p x).mass X) :
    d.Moves e.toDelayData F δ k := by
  refine ⟨ex, ?_⟩
  intro S hs T ht ε he
  have b : ∀ᶠ x in 𝓝[>] 0, ∀ X ∈ S, (p x).mass X ≤ d.mass X + ε :=
    (eventually_all_finite hs).mpr fun X _ =>
      (h.mass X).eventually_le_const (lt_add_of_pos_right _ he)
  have c : ∀ᶠ x in 𝓝[>] 0, ∀ X ∈ T, (q x).mass X ≤ e.mass X + ε :=
    (eventually_all_finite ht).mpr fun X _ =>
      (g.mass X).eventually_le_const (lt_add_of_pos_right _ he)
  obtain ⟨x,hx,ax,bx,cx⟩ := (eventually_mem_nhdsWithin.and (a.and (b.and c))).exists
  exact ⟨_,_,ax,h.fits hx,g.fits hx,bx,cx⟩

end DelayedPrice.Snug

namespace Probe.Net

variable {α I : Type} {U : UFrame I}
  {L : α → Dial} {s t u : Finset α}
  {C D E : Finset α → DGCat.{0}}
  [∀ s, Stable (C s)] [∀ s, Stable (D s)] [∀ s, Stable (E s)]
  {m : Net L C} {n : Net L D} {o : Net L E}
  {P : Val (C ∅)} {Q : Val (D ∅)} {R : Val (E ∅)}
  {p : Port U P.1 (C s)} {q : Port U Q.1 (D t)} {r : Port U R.1 (E u)}

variable [FrontAPI] [DecidableEq α]
    {d d' : DelayedPrice (D t).triCat} {i : α}

lemma Projector.inlay {f} (h : m.Projector n P Q i f) (e : Step s i t)
    (a : m.AtPort P s p) (b : d.Snug (n.marking Q t i 1)) :
    Inlay p.delay d (f e) := by
  have di : ∀ᶠ x in 𝓝[>] 0, (m.tidePrice P s x).Display (n.marking Q t i 1 x) (f e) := by
    filter_upwards [eventually_mem_nhdsWithin] with x hx
    unfold tidePrice
    rw [m.price_congr P (z' := mark i 1 x) (fun _ _ => hx) (fun j hj => by
      unfold mark
      rw [Function.update_of_ne ((e.before j).mp hj).2])]
    exact h.display e (mark_mem i one_pos hx) (by simp [mark, pole_one])
  constructor
  · refine a.snug.moves b (h.enhances e).exact (di.mono fun x dx =>
      ⟨dx.sends, fun X => ?_⟩)
    rw [dx.mass, one_mul]
  · intro X
    exact tendsto_nhds_unique (b.charge _) ((a.snug.charge X).congr'
      (di.mono fun _ dx => (dx.charge X).symm))
  · intro X r
    exact tendsto_nhds_unique (b.test _ _) ((a.snug.test r X).congr'
      (di.mono fun _ dx => (dx.r r X).symm))

variable [LinearDisk]

lemma marking_end (hi : i ∈ t) {y} (hy : 0 < y)
    (a : d.Snug (n.marking Q t i y)) (b : n.AtPort Q t q) :
    d.Moves q.delay.toDelayData (𝟭 _) (1/2) 1 := by
  refine a.moves b.snug (D t).triCat.exact_id ?_
  filter_upwards [Ioc_mem_nhdsGT hy] with x hx
  rw [show n.tidePrice Q t x = n.marking Q t i x x from by
    have j : mark i x x = fun _ => pole x :=
      Function.update_eq_self _ _
    unfold marking
    rw [j]; rfl]
  obtain ⟨u,v,_⟩ := n.marking_step Q hi hx.1 hx.1 hx.2
  exact ⟨(u.symm.mono (swing_lt hx.1 hy).le).sends,fun X => by rw [one_mul]; exact v X⟩

lemma glaze (ps : Q.1.Passive) (hi : i ∈ t) (a : d.Snug (n.marking Q t i 1))
    (b : n.AtPort Q t q) : Glaze d q.delay where
  real Y := by
    obtain ⟨_,g⟩ := n.marking_lin Q.1.isCharge ps hi Y
    rw [tide_charge b.snug, marking_charge one_pos a, g]
  moves := marking_end hi one_pos a b
  middle y hy h := by
    obtain ⟨d',a'⟩ := n.marking_exit Q t i hy
    refine ⟨d',a.moves a' (D t).triCat.exact_id ?_, a'.moves a (D t).triCat.exact_id ?_,
      marking_end hi hy a' b, ?_⟩
    · filter_upwards [eventually_mem_nhdsWithin] with x hx
      obtain ⟨u,v,_⟩ := n.marking_step Q hi hx hy h
      exact ⟨(u.symm.mono (swing_lt hy one_pos).le).sends,fun X => by rw [one_mul]; exact v X⟩
    · filter_upwards [eventually_mem_nhdsWithin] with x hx
      obtain ⟨u,_,v⟩ := n.marking_step Q hi hx hy h
      exact ⟨(u.mono (swing_lt hy one_pos).le).sends,v⟩
    · intro X
      obtain ⟨_,g⟩ := n.marking_lin Q.1.isCharge ps hi X
      rw [marking_charge hy a', marking_charge one_pos a, g, g]
      simp

lemma Projector.projects_at [U.CI] [BUP.Law] {f} (h : m.Projector n P Q i f) (e : Step s i t)
    (ps : Q.1.Passive) (a : m.AtPort P s p) (b : n.AtPort Q t q) :
    p.Projects q (f e) := by
  obtain ⟨_,j⟩ := n.marking_exit Q t i one_pos
  exact projects_of_glaze (h.inlay e a j) (glaze ps e.here j b)

end Probe.Net

namespace Probe

public theorem bankAPI [FrontAPI] [LinearDisk] [BUP.Law] : BankAPI := by
  classical
  constructor
  intro I U _ α L
  let H : Harbor U L := ⟨fun n P s => (n.exists_atPort P U s).choose⟩
  have ok {C} [∀ s, Stable (C s)] (n : Net L C) (P s) :
      n.AtPort P s (H.port n P s) := (n.exists_atPort P U s).choose_spec
  exact ⟨H, {
    valid n P s := (ok n P s).valid
    begins n P := (ok n P ∅).begins
    projects h ps e := h.projects_at e ps (ok ..) (ok ..)
    tensors h e := h.tensors_at e (ok ..) (ok ..) (ok ..)
  }⟩

end Probe
end OAI.NumberTheory.Langlands
