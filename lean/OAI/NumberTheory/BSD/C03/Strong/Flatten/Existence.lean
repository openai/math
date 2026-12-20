module

public import OAI.NumberTheory.BSD.C03.Strong.Flatten.Row
public import OAI.NumberTheory.BSD.C03.Transport.LimitGap
public import OAI.NumberTheory.BSD.C03.Transport.Proto
import OAI.NumberTheory.BSD.Cat.Ultra.Flatten
import OAI.NumberTheory.BSD.Cat.Arrow.Rank
import OAI.NumberTheory.BSD.Cat.Ultra.LimitMore
import OAI.NumberTheory.BSD.C03.Slope.Law
import OAI.NumberTheory.BSD.Prob.Law.Weak
import OAI.NumberTheory.BSD.Prob.Law.Tail
import OAI.NumberTheory.BSD.C03.Transport.Slow
import OAI.NumberTheory.RankCircuits.Cash

noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Filter Topology Function
namespace OAI.NumberTheory.BSD.AC.Transport

namespace Inverts
variable {ι : Type} {u : Ultrafilter ι} {A : ι → AC} {B C : AC}
variable [∀ i, (A i).Tensor] [B.Tensor] [C.Tensor]
variable {S : Transport u A B} {X Y : ∀ i, (A i).Bundle} {f : ∀ i, X i ⟶ᵦ Y i}
variable {R : Generic u A C}
variable (h : S.Inverts f)

/-- Moving a penalized law limit across a span. In the auxiliary flat
limit the laws for both penalties have the same limit, because the
penalties transfer to the same list. The same comparison applies to
the proposed limit objects via generic links. -/
theorem law_lim_iff (h : S.Inverts f)
    {x : C.Bundle}
    {l : R.G.Link (fun i => (X i).fiber) x.fiber}
    {m : R.G.Link (fun i => (Y i).fiber) x.fiber}
    (hr : l.relHom m (fun i => (f i).fiber) x.fiber.id) :
    LawLim u X x l.cut ↔ LawLim u Y x m.cut := by
  obtain ⟨z, a, b, e⟩ := h
  have hs : a.fiber.relHom b.fiber (fun i => (f i).fiber) z.fiber.id := e.fiber
  constructor
  · intro g p
    let s (V : ∀ i, (Y i).Cut) (i : ι) := (f i).fiber.comap (V i)
    have eq := tendsto_nhds_unique (a.tendsto_penalized (p.push s)) (g _)
    rw [Penalty.push_push, Penalty.push_push] at eq
    have e₁ : (fun V => a.fiber.cut (s V)) = b.fiber.cut := by
      funext V
      exact (hs.comap (b.fiber.rel_cut V)).eq
    have e₂ : (fun V => l.cut (s V)) = m.cut := by
      funext V
      exact (hr.comap (m.rel_cut V)).eq
    rw [e₁, e₂] at eq
    rw [← eq]
    exact b.tendsto_penalized p
  · intro g p
    let s (V : ∀ i, (X i).Cut) (i : ι) := (f i).fiber.map (V i)
    have eq := tendsto_nhds_unique (b.tendsto_penalized (p.push s)) (g _)
    rw [Penalty.push_push, Penalty.push_push] at eq
    have e₁ : (fun V => b.fiber.cut (s V)) = a.fiber.cut := by
      funext V
      exact (hs.map (a.fiber.rel_cut V)).eq.trans (Hom.id_map _)
    have e₂ : (fun V => m.cut (s V)) = l.cut := by
      funext V
      exact (hr.map (l.rel_cut V)).eq.trans (Hom.id_map _)
    rw [e₁, e₂] at eq
    rw [← eq]
    exact a.tendsto_penalized p

variable {x y : C.G.Obj}

include h

theorem bijective_gen (l : R.G.Link (fun i => (X i).fiber) x)
    (m : R.G.Link (fun i => (Y i).fiber) y) :
    Bijective (l.map m (fun i => (f i).fiber)) := by
  obtain ⟨z, a, b, e⟩ := h
  have g := l.rel_map m (fun i => (f i).fiber)
  constructor
  · rw [← Hom.ker_eq_bot, R.limit.eq_iff g.ker l.rel_bot,
      ← S.limit.eq_iff e.fiber.ker a.fiber.rel_bot, Hom.ker_eq_bot]
    exact injective_id
  · rw [← Hom.range_eq_top, R.limit.eq_iff g.range m.rel_top,
      ← S.limit.eq_iff e.fiber.range b.fiber.rel_top, Hom.range_eq_top]
    exact surjective_id

theorem left_gen (m : R.G.Link (fun i => (Y i).fiber) x) :
    ∃ l : R.G.Link (fun i => (X i).fiber) x, l.relHom m (fun i => (f i).fiber) x.id := by
  have g : R.G.adm (fun i => (X i).fiber) := R.admG (by
    simpa only [Pi.one_apply, one_mul] using S.limit.bounded (S.adm_fiber h.ui_left))
  obtain ⟨y, ⟨l⟩⟩ := R.G.has g
  let e : y ≅ₒ x := ⟨_, h.bijective_gen l m⟩
  have t : l.relHom m (fun i => (f i).fiber) e.hom := rfl
  exact ⟨_, by simpa using t.comp (l.rel_relink e).symm.hom⟩

theorem right_gen (l : R.G.Link (fun i => (X i).fiber) x) :
    ∃ m : R.G.Link (fun i => (Y i).fiber) x, l.relHom m (fun i => (f i).fiber) x.id := by
  have g : R.G.adm (fun i => (Y i).fiber) := R.admG (by
    simpa only [Pi.one_apply, one_mul] using S.limit.bounded (S.adm_fiber h.ui_right))
  obtain ⟨y, ⟨m⟩⟩ := R.G.has g
  let e : x ≅ₒ y := ⟨_, h.bijective_gen l m⟩
  have t : l.relHom m (fun i => (f i).fiber) e.hom := rfl
  exact ⟨_, by simpa using (m.rel_relink e.symm).hom.comp t⟩

end Inverts

namespace Flatten.Build

variable {ι : Type} {κ : ι → Type} {u : Ultrafilter ι} {v : ∀ i, Ultrafilter (κ i)}
variable {A : Sigma κ → AC} {B : ι → AC} {C : AC}
variable [∀ k, (A k).Tensor] [∀ i, (B i).Tensor] [C.Tensor]
variable {P : Transport u B C}
variable {Q : ∀ i, Transport (v i) (fun j => A ⟨i, j⟩) (B i)}
variable {R : Generic (uSum u v) A C}
variable {D : AC} [D.Tensor] (S : Transport (uSum u v) A D)
variable (F : P.G.Composes Sigma.mk (fun i => (Q i).G) R.G)

def Tamed : Prop :=
  ∀ X : ∀ k, (A k).Bundle, UI (uSum u v) X →
    ∃ (M T : ∀ k, (A k).Bundle) (p : ∀ k, M k ⟶ᵦ X k) (q : ∀ k, M k ⟶ᵦ T k),
      S.Inverts p ∧ S.Inverts q ∧ ∀ i, UI (v i) (fun j => T ⟨i,j⟩)

def Genuine (X : ∀ k, (A k).Bundle) (x : C.Bundle)
    (l : R.G.Link (fun k => (X k).fiber) x.fiber) : Prop :=
  ∃ (Y : ∀ i, (B i).Bundle) (a : ∀ i, (Q i).Link (fun j => X ⟨i,j⟩) (Y i)) (b : P.Link Y x),
    l = F.link (fun i => (a i).fiber) b.fiber

def Pass (X : ∀ k, (A k).Bundle) (x : C.Bundle)
    (l : R.G.Link (fun k => (X k).fiber) x.fiber) : Prop :=
  ∃ (M T : ∀ k, (A k).Bundle) (p : ∀ k, M k ⟶ᵦ X k) (q : ∀ k, M k ⟶ᵦ T k)
    (m : R.G.Link (fun k => (M k).fiber) x.fiber) (t : R.G.Link (fun k => (T k).fiber) x.fiber),
    S.Inverts p ∧ S.Inverts q ∧ Genuine F T x t ∧
    m.relHom l (fun k => (p k).fiber) x.fiber.id ∧ m.relHom t (fun k => (q k).fiber) x.fiber.id

variable {S F}
variable {X X' : ∀ k, (A k).Bundle} {x x' : C.Bundle}
variable {l : R.G.Link (fun k => (X k).fiber) x.fiber}
variable {l' : R.G.Link (fun k => (X' k).fiber) x'.fiber}

namespace Genuine

theorem pass (g : Genuine F X x l) (S : Transport (uSum u v) A D) :
    Pass S F X x l := by
  have ui : UI (uSum u v) X := by
    obtain ⟨_, a, b, _⟩ := g
    exact ui_flat a b
  exact ⟨X, X, _, _, l, l, S.inverts_id ui, S.inverts_id ui, g, l.rel_id, l.rel_id⟩

theorem law (g : Genuine F X x l) : LawLim (uSum u v) X x l.cut := by
  obtain ⟨Y, a, b, rfl⟩ := g
  intro p
  let inner (U : ∀ k, (X k).Cut) i := (a i).fiber.cut (fun j => U ⟨i,j⟩)
  have hb := b.tendsto_penalized (p.push inner)
  rw [Penalty.push_push p inner b.fiber.cut] at hb
  have e : (F.link (X := fun k => (X k).fiber) (fun i => (a i).fiber) b.fiber).cut =
      (fun U => b.fiber.cut (inner U)) := funext (F.link_cut _ _)
  rw [e]
  refine tendsto_uSum (.of_forall fun i => ?_) hb
  simpa only [Penalty.push_push] using
    (a i).tendsto_penalized (p.push (fun U j => U ⟨i,j⟩))

theorem unit (m : F.IsMonoidal) :
    Genuine F (fun k => (A k).unit) C.unit R.G.unitLink :=
  ⟨_, fun i => (Q i).unit, P.unit, m.link_unit.symm⟩

theorem prod (g : Genuine F X x l) (g' : Genuine F X' x' l') :
    Genuine F (fun k => X k ×ᵦ X' k) (x ×ᵦ x') (l.prod l') := by
  obtain ⟨_, a, b, rfl⟩ := g
  obtain ⟨_, c, d, rfl⟩ := g'
  exact ⟨_, fun i => (a i).prod (c i), b.prod d, (F.link_prod ..).symm⟩

theorem tens (g : Genuine F X x l) (g' : Genuine F X' x' l') (m : F.IsMonoidal) :
    Genuine F (fun k => X k ⊗ᵦ X' k) (x ⊗ᵦ x') (l.tens l') := by
  obtain ⟨_, a, b, rfl⟩ := g
  obtain ⟨_, c, d, rfl⟩ := g'
  exact ⟨_, fun i => (a i).tens (c i), b.tens d, (m.link_tens ..).symm⟩

variable (F)

theorem lift [P.IsLimit] [∀ i, (Q i).IsLimit] (x : C.Bundle) :
    ∃ X l, Genuine F X x l := by
  obtain ⟨Y, ⟨b⟩⟩ := P.lift x
  choose X a using fun i => (Q i).lift (Y i)
  exact ⟨fun k => X _ k.2, _, _, fun i => (a i).some, b, rfl⟩

theorem has (hy : ∀ i, UI (v i) (fun j => X ⟨i,j⟩))
    (S : Transport (uSum u v) A D) (hx : UI (uSum u v) X) :
    ∃ x l, Genuine F X x l := by
  choose Y a using fun i => (Q i).has (hy i)
  obtain ⟨x, ⟨b⟩⟩ := P.has (ui_outer (fun i => (a i).some) (S.root hx))
  exact ⟨x, _, Y, fun i => (a i).some, b, rfl⟩

end Genuine

namespace Pass

theorem ui (g : Pass S F X x l) : UI (uSum u v) X := by
  obtain ⟨_, _, _, _, _, _, hp, _⟩ := g
  exact hp.ui_right

theorem law (g : Pass S F X x l) : LawLim (uSum u v) X x l.cut := by
  obtain ⟨_, _, _, _, _, _, hp, hq, k, a, b⟩ := g
  exact (hp.law_lim_iff a).mp <| (hq.law_lim_iff b).mpr k.law

theorem prod (g : Pass S F X x l) (g' : Pass S F X' x' l') :
    Pass S F (fun k => X k ×ᵦ X' k) (x ×ᵦ x') (l.prod l') := by
  obtain ⟨M, T, _, _, m, t, hp, hq, k, a, b⟩ := g
  obtain ⟨M', T', _, _, m', t', hp', hq', k', a', b'⟩ := g'
  exact ⟨fun k => M k ×ᵦ M' k, fun k => T k ×ᵦ T' k, _, _,
    m.prod m', t.prod t', hp.prodMap hp', hq.prodMap hq', k.prod k',
    a.prodMap a', b.prodMap b'⟩

theorem tens (g : Pass S F X x l) (g' : Pass S F X' x' l') (h : F.IsMonoidal) :
    Pass S F (fun k => X k ⊗ᵦ X' k) (x ⊗ᵦ x') (l.tens l') := by
  obtain ⟨M, T, _, _, m, t, hp, hq, k, a, b⟩ := g
  obtain ⟨M', T', _, _, m', t', hp', hq', k', a', b'⟩ := g'
  refine ⟨fun k => M k ⊗ᵦ M' k, fun k => T k ⊗ᵦ T' k, _, _,
    m.tens m', t.tens t', hp.tens hp', hq.tens hq', k.tens k' h, ?_, ?_⟩
  · simpa only [id_tens_id] using! a.tens a'
  · simpa only [id_tens_id] using! b.tens b'

theorem has (F : P.G.Composes Sigma.mk (fun i => (Q i).G) R.G)
    (tame : Tamed S) (hx : UI (uSum u v) X) :
    ∃ x l, Pass S F X x l := by
  obtain ⟨_, _, _, _, hp, hq, ht⟩ := tame X hx
  obtain ⟨x, t, k⟩ := Genuine.has F ht S hq.ui_right
  obtain ⟨m, b⟩ := hq.left_gen t
  obtain ⟨l, a⟩ := hp.right_gen m
  exact ⟨x, l, _, _, _, _, m, t, hp, hq, k, a, b⟩

end Pass

variable [UpgradeAPI] [P.IsLimit] [∀ i, (Q i).IsLimit]

theorem exists_with (m : F.IsMonoidal) (w : R.G.Ultra (uSum u v)) (tame : Tamed S) :
    ∃ T : Transport (uSum u v) A C, T.IsLimit ∧ Nonempty (P.Flatten Q T) := by
  let p : Proto (uSum u v) A C := {
    toGeneric := R
    pass := Pass S F
    ui := Pass.ui
    has := Pass.has F tame
    unit := (Genuine.unit m).pass S
    prod := Pass.prod
    tens := fun g g' => g.tens g' m
    penalized := Pass.law
  }
  obtain ⟨e⟩ := p.upgrade
  let := P.ufree
  refine ⟨e.transport, isLimit_of_lift _ w ?_, ⟨⟨F, m, ?_⟩⟩⟩
  · intro x
    obtain ⟨Y, _, g⟩ := Genuine.lift F x
    exact ⟨Y, ⟨e.link (g.pass S)⟩⟩
  · exact fun a b => ⟨e.link (Genuine.pass ⟨_, a, b, rfl⟩ S), rfl⟩

variable (P Q)

theorem exists_of_tamed (tame : Tamed S) :
    ∃ T : Transport (uSum u v) A C, T.IsLimit ∧ Nonempty (P.Flatten Q T) := by
  obtain ⟨G, _, _, F, w, m⟩ := P.ultra.exists_flatten_monoidal
    (C := fun k => (A k).G) (Q := fun i => (Q i).G) (fun i => (Q i).ultra)
  let R : Generic (uSum u v) A C := {
    stable := S.stable
    G := G
    limit := w.toLimit
    admG := fun h => w.adm (by simpa only [Pi.one_apply, one_mul])
  }
  exact exists_with (R := R) (F := F) m w tame

end Flatten.Build

end OAI.NumberTheory.BSD.AC.Transport

/-!
## Taming rows

A flat UI array may have no UI rows. For almost all rows the absolute
first moments and ranks are bounded along the inner ultrafilter. On
these rows, slow truncation gives a replacement with UI along the row.

This is done by spans of arrows with tiny rank defects, and with law
domination toward one end (truncation to a submeasure). Thus UI is
preserved in one direction, and these arrows are inverted in any flat
transport whenever the big side is UI (by generic bijectivity and
equality of mass for the limit bundles).

This gives the flat equivalence to an array with UI rows needed
above and, moreover, existence of row presentations when we have
inner generic links for the input array with some forms available at
the targets (for use on exceptional rows).
-/

namespace OAI.NumberTheory.BSD.AC.Transport.Flatten.Build

section

variable {ι : Type} {u : Ultrafilter ι} {A : ι → AC} {B : AC}
variable {X M T : ∀ i, (A i).Bundle}

/-- A sublaw with rank loss tending to zero. -/
structure Loss (u : Ultrafilter ι) (X M : ∀ i, (A i).Bundle) : Prop where
  le : ∀ᶠ i in (u : Filter ι), (M i).law ≤ (X i).law
  rank : Tendsto (fun i => (X i).rank - (M i).rank) u (𝓝 0)

structure Thin (u : Ultrafilter ι) (p : ∀ i, M i ⟶ᵦ X i) (q : ∀ i, M i ⟶ᵦ T i) : Prop where
  left : Loss u X M
  right : Loss u M T
  mono : ∀ᶠ i in (u : Filter ι), Injective (p i).fiber
  epi : ∀ᶠ i in (u : Filter ι), Surjective (q i).fiber

theorem Loss.ui (h : Loss u X M) (hx : UI u X) : UI u M :=
  Law.UI.of_le hx (h.le.mono fun _ => Law.mass_mono)
    (fun s => h.le.mono fun _ hi => Law.call_mono_measure hi s)
    (fun s => h.le.mono fun _ hi => Law.put_mono_measure hi s)

variable [∀ i, (A i).Tensor] [B.Tensor] {P : Transport u A B}
variable {x m t : B.G.Obj}

theorem Loss.vol (h : Loss u X M)
    (a : P.G.Link (fun i => (X i).fiber) x)
    (b : P.G.Link (fun i => (M i).fiber) m) : x.vol = m.vol :=
  sub_eq_zero.mp <| tendsto_nhds_unique
    ((P.limit.tendsto_vol_one a).sub (P.limit.tendsto_vol_one b)) h.rank

private theorem mean_eq {a b : Law} (h : a.mass = b.mass)
    (hc : a.call ≤ b.call) (hp : a.put ≤ b.put) : a.mean = b.mean := by
  apply le_antisymm
  · rw [← add_zero a.mean, ← add_zero b.mean]
    refine le_of_tendsto_of_tendsto' (a.put_tendsto.const_add _) (b.put_tendsto.const_add _) ?_
    intro t
    -- call = put + mean - t * mass, so compare mean + put
    cash [a.call_sub_put t, b.call_sub_put t, hc t]
  · rw [← sub_zero a.mean, ← sub_zero b.mean]
    refine le_of_tendsto_of_tendsto' (b.call_tendsto.const_sub _) (a.call_tendsto.const_sub _) ?_
    intro t
    cash [a.call_sub_put t, b.call_sub_put t, hp t]

theorem Loss.mass (h : Loss u X M) {y z : B.Bundle}
    (a : P.Link X y) (b : P.Link M z) : y.mass = z.mass := by
  rw [← y.mean_law, ← z.mean_law]
  refine (mean_eq ?_ ?_ ?_).symm
  · rw [Bundle.mass_law, Bundle.mass_law]
    exact (h.vol a.fiber b.fiber).symm
  · exact fun s => le_of_tendsto_of_tendsto
      (b.tendsto_law.law_call s) (a.tendsto_law.law_call s)
      (h.le.mono fun _ hi => Law.call_mono_measure hi s)
  · exact fun s => le_of_tendsto_of_tendsto
      (b.tendsto_law.law_put s) (a.tendsto_law.law_put s)
      (h.le.mono fun _ hi => Law.put_mono_measure hi s)

namespace Thin

variable {p : ∀ i, M i ⟶ᵦ X i} {q : ∀ i, M i ⟶ᵦ T i}
variable (h : Thin u p q)
include h

theorem bij_left {a : P.G.Link (fun i => (X i).fiber) x}
    {b : P.G.Link (fun i => (M i).fiber) m} {f : m ⟶ₒ x}
    (e : b.relHom a (fun i => (p i).fiber) f) : Bijective f :=
  have hi := P.limit.injective e h.mono
  ⟨hi, Hom.rk_eq_tgt.mp ((Hom.rk_of_injective hi).trans (h.left.vol a b).symm)⟩

theorem bij_right {b : P.G.Link (fun i => (M i).fiber) m}
    {c : P.G.Link (fun i => (T i).fiber) t} {f : m ⟶ₒ t}
    (e : b.relHom c (fun i => (q i).fiber) f) : Bijective f :=
  have hs := P.limit.surjective e h.epi
  ⟨Hom.rk_eq_src.mp ((Hom.rk_of_surjective hs).trans (h.right.vol b c).symm), hs⟩

theorem inverts (P : Transport u A B) (hx : UI u X) :
    P.Inverts p ∧ P.Inverts q :=
  let a := P.root hx
  let b := P.root (h.left.ui hx)
  let c := P.root (h.right.ui b.ui)
  ⟨.of_map b a ((b.map a p).bijective_obj (h.bij_left (b.rel_map a p).fiber)
      (h.left.mass a b).le),
    .of_map b c ((b.map c q).bijective_obj (h.bij_right (b.rel_map c q).fiber)
      (h.right.mass b c).ge)⟩

theorem exists_left (a : P.G.Link (fun i => (X i).fiber) x) :
    ∃ b : P.G.Link (fun i => (M i).fiber) x, b.relHom a (fun i => (p i).fiber) x.id := by
  have v := (P.limit.tendsto_vol_one a).sub h.left.rank
  simp only [Bundle.rank, sub_zero, sub_sub_cancel] at v
  obtain ⟨y, ⟨b⟩⟩ := P.G.has (P.admG ⟨_, v.eventually_le_const (lt_add_one _)⟩)
  let e : y ≅ₒ x := ⟨_, h.bij_left (b.rel_map a _)⟩
  have j : b.relHom a (fun i => (p i).fiber) e.hom := rfl
  exact ⟨_, by simpa using j.comp (b.rel_relink e).symm.hom⟩

theorem exists_right (b : P.G.Link (fun i => (M i).fiber) x) (ht : UI u T) :
    ∃ (L : B.Form x) (c : P.Link T L.bundle),
      b.relHom c.fiber (fun i => (q i).fiber) x.id := by
  obtain ⟨y, ⟨c⟩⟩ := P.G.has (P.adm_fiber ht)
  let e : x ≅ₒ y := ⟨_, h.bij_right (b.rel_map c _)⟩
  let z := P.image ht (P.C.root (P.adm_ui ht)) (c.relink e.symm)
  let d : P.Link T z := P.imageLink ..
  refine ⟨z.form, d.moveTo (fun _ => .refl _) z.bundleIso d.fiber d.fiber.rel_refl, ?_⟩
  have j : b.relHom c (fun i => (q i).fiber) e.hom := rfl
  simpa using! ((c.rel_relink e.symm).hom.comp j)

end Thin
end

section
variable {ι : Type} {κ : ι → Type} {u : Ultrafilter ι} {v : ∀ i, Ultrafilter (κ i)}
variable {A : Sigma κ → AC} {X M T : ∀ k, (A k).Bundle}

theorem loss_sum
    (h : ∀ᶠ i in (u : Filter ι), Loss (v i) (fun j => X ⟨i,j⟩) (fun j => M ⟨i,j⟩)) :
    Loss (uSum u v) X M :=
  ⟨eventually_uSum.mpr (h.mono fun _ hi => hi.le),
    tendsto_uSum (h.mono fun _ hi => hi.rank) tendsto_const_nhds⟩

theorem thin_sum (p : ∀ k, M k ⟶ᵦ X k) (q : ∀ k, M k ⟶ᵦ T k)
    (h : ∀ᶠ i in (u : Filter ι), Thin (v i) (fun j => p ⟨i,j⟩) (fun j => q ⟨i,j⟩)) :
    Thin (uSum u v) p q :=
  ⟨loss_sum (h.mono fun _ hi => hi.left), loss_sum (h.mono fun _ hi => hi.right),
    eventually_uSum.mpr (h.mono fun _ hi => hi.mono),
    eventually_uSum.mpr (h.mono fun _ hi => hi.epi)⟩

end

def CanTame {ι : Type} (u : Ultrafilter ι) {A : ι → AC} (X : ∀ i, (A i).Bundle) : Prop :=
  ∃ (M T : ∀ i, (A i).Bundle) (p : ∀ i, M i ⟶ᵦ X i) (q : ∀ i, M i ⟶ᵦ T i),
    Thin u p q ∧ UI u T

section
variable {ι : Type} {u : Ultrafilter ι} {A : ι → AC} {B : AC}
variable [∀ i, (A i).Tensor] [B.Tensor] {X : ∀ i, (A i).Bundle}
variable (P : Transport u A B)

include P in
theorem choose_plain (X : ∀ i, (A i).Bundle) :
    ∃ (M T : ∀ i, (A i).Bundle) (p : ∀ i, M i ⟶ᵦ X i) (q : ∀ i, M i ⟶ᵦ T i),
      (CanTame u X → Thin u p q) ∧ UI u T := by
  by_cases h : CanTame u X
  · obtain ⟨_, _, _, _, t, w⟩ := h
    exact ⟨_, _, _, _, fun _ => t, w⟩
  · exact ⟨X, _, 0, 0, fun g => (h g).elim, P.unit.ui⟩

theorem choose_for [P.IsLimit] {x : B.G.Obj}
    (a : P.G.Link (fun i => (X i).fiber) x) (hx : Nonempty (B.Form x)) :
    ∃ (M T : ∀ i, (A i).Bundle) (p : ∀ i, M i ⟶ᵦ X i) (q : ∀ i, M i ⟶ᵦ T i)
      (b : P.G.Link (fun i => (M i).fiber) x) (L : B.Form x) (c : P.Link T L.bundle),
      CanTame u X → Thin u p q ∧ b.relHom a (fun i => (p i).fiber) x.id ∧
        b.relHom c.fiber (fun i => (q i).fiber) x.id := by
  by_cases h : CanTame u X
  · obtain ⟨_, _, _, _, t, w⟩ := h
    obtain ⟨b, k⟩ := t.exists_left a
    obtain ⟨_, c, g⟩ := t.exists_right b w
    exact ⟨_, _, _, _, b, _, c, fun _ => ⟨t, k, g⟩⟩
  · obtain ⟨L⟩ := hx
    obtain ⟨T, ⟨c⟩⟩ := P.lift L.bundle
    exact ⟨X, T, 0, 0, a, L, c, fun g => (h g).elim⟩

end

section
variable {ι : Type} {κ : ι → Type} {u : Ultrafilter ι} {v : ∀ i, Ultrafilter (κ i)}
variable {A : Sigma κ → AC} {B : ι → AC} {C : AC}
variable [∀ k, (A k).Tensor] [∀ i, (B i).Tensor] [C.Tensor]
variable {P : Transport u B C}
variable {Q : ∀ i, Transport (v i) (fun j => A ⟨i, j⟩) (B i)}

theorem tamed (S : Transport (uSum u v) A C)
    (Q : ∀ i, Transport (v i) (fun j => A ⟨i, j⟩) (B i))
    (t : ∀ X : ∀ k, (A k).Bundle, UI (uSum u v) X →
      ∀ᶠ i in (u : Filter ι), CanTame (v i) (fun j => X ⟨i,j⟩)) :
    Tamed S := by
  intro X hx
  choose M T p q h using fun i => choose_plain (Q i) (fun j => X ⟨i,j⟩)
  have g := thin_sum (A := A) (X := X) (M := fun k => M _ k.2) (T := fun k => T _ k.2)
    (fun k => p _ k.2) (fun k => q _ k.2) ((t X hx).mono fun i => (h i).1)
  obtain ⟨e, d⟩ := g.inverts S hx
  exact ⟨_, _, _, _, e, d, fun i => (h i).2⟩

theorem row {R : Transport (uSum u v) A C} (f : P.Flatten Q R)
    [∀ i, (Q i).IsLimit]
    {X : ∀ k, (A k).Bundle} (hx : UI (uSum u v) X)
    (t : ∀ᶠ i in (u : Filter ι), CanTame (v i) (fun j => X ⟨i,j⟩))
    {y : ∀ i, (B i).G.Obj}
    (a : ∀ i, (Q i).G.Link (fun j => (X ⟨i,j⟩).fiber) (y i))
    (hy : ∀ i, Nonempty ((B i).Form (y i))) :
    ∃ L : ∀ i, (B i).Form (y i), f.Row X (fun i => (L i).bundle) a := by
  choose M T p q b L c h using fun i =>
    choose_for (X := fun j => X ⟨i,j⟩) (Q i) (a i) (hy i)
  have g := thin_sum (A := A) (X := X) (M := fun k => M _ k.2) (T := fun k => T _ k.2)
    (fun k => p _ k.2) (fun k => q _ k.2) (t.mono fun i hi => (h i hi).1)
  obtain ⟨e, d⟩ := g.inverts R hx
  exact ⟨L, ⟨⟨_, _, _, _, e, d, b, c,
    t.mono fun i hi => (h i hi).2.1, t.mono fun i hi => (h i hi).2.2⟩⟩⟩

end

section

theorem canTame {ι : Type} {u : Ultrafilter ι} [UFree u] {A : ι → AC}
    (X : ∀ i, (A i).Bundle) {c : ℝ}
    (h : ∀ᶠ i in (u : Filter ι), (X i).law.mass + (X i).law.absMean ≤ c) :
    CanTame u X := by
  simp only [Law.absMean_eq, Bundle.mass_law, Bundle.call_law, Bundle.put_law] at h
  have e := h.mono (fun i hi => show (X i).rank ≤ c ∧ (X i).call 0 ≤ c ∧ (X i).put 0 ≤ c by
    have := (X i).rank_nonneg
    have := (X i).call_nonneg 0
    have := (X i).put_nonneg 0
    exact ⟨by cash, by cash, by cash⟩)
  obtain ⟨s, _, _, t, r, r'⟩ := UI.exists_middle
    ⟨_, e.mono fun _ hi => hi.1⟩ ⟨_, e.mono fun _ hi => hi.2.1⟩ ⟨_, e.mono fun _ hi => hi.2.2⟩
  let M i := (X i).high (-s i)
  refine ⟨M, _, fun i => (X i).incl _ ((X i).good_strict _),
    fun i => (M i).proj _ ((M i).good_strict _), ⟨?_, ?_,
    .of_forall fun _ => Cut.incl_injective _,
    .of_forall fun _ => Cut.proj_surjective _⟩, t⟩
  · exact ⟨.of_forall fun _ => Bundle.law_high_le _ _,
      r.congr fun i => eq_sub_of_add_eq' (Bundle.rank_high_add_low ..)⟩
  · exact ⟨.of_forall fun _ => Bundle.law_low_le _ _,
      r'.congr fun i => eq_sub_of_add_eq (Bundle.rank_high_add_low ..)⟩

theorem canTame_rows {ι : Type} {κ : ι → Type} {u : Ultrafilter ι} {v : ∀ i, Ultrafilter (κ i)}
    [∀ i, UFree (v i)] {A : Sigma κ → AC} (X : ∀ k, (A k).Bundle) (hx : UI (uSum u v) X) :
    ∀ᶠ i in (u : Filter ι), CanTame (v i) (fun j => X ⟨i,j⟩) := by
  obtain ⟨_, h⟩ := Law.UI.bdd hx
  exact (eventually_uSum.mp h).mono fun _ hi => canTame _ hi

end

public theorem rowAPI : RowAPI := by
  constructor
  intro ι κ u v A B C _ _ _ P Q _ R f X y hx a hy
  let : ∀ i, UFree (v i) := fun i => (Q i).ufree
  exact row f hx (canTame_rows X hx) a hy

public theorem flattenAPI [LimitAPI] [UpgradeAPI] : FlattenAPI := by
  constructor
  intro ι κ u v B C _ _ P _ A _ _ Q _
  let := P.ufree
  let : ∀ i, UFree (v i) := fun i => (Q i).ufree
  obtain ⟨_, _, S, _⟩ := exists_limit (uSum u v) A
  exact exists_of_tamed P Q (tamed S Q canTame_rows)


end OAI.NumberTheory.BSD.AC.Transport.Flatten.Build
