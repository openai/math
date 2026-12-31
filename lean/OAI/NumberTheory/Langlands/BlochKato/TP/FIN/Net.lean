module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Console
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Signal
public import OAI.NumberTheory.Langlands.BlochKato.TP.Bearing

/-!
# Wiring the rational wharfs and the daylight reflection

Given a signal and a way to insert the caps into the Laurent
terms for that signal at each finite level.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Studio Local CMP

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {A : Stage K} {p : ℕ} [Fact p.Prime]
  {I : Type} [Fintype I] [DecidableEq I]
open Tower Function
namespace Bench
variable {Q : Bench A p I} {ok : Holes → Holes → Prop} {g : Q.Cool ok}
  {κ : Type} [Fintype κ]
  {W : Nominal A.E.R} {B : Album W}
  {i : Ink p I κ} {k : ℝ} {v : ↥Q.S}

abbrev ModeIndex (Q : Bench A p I) := Mode.places p Q.S

structure Net (Q : Bench A p I) {v : ↥Q.S} (z : Signal B i Q.S k v) where
  into (X : Fan) (x : ℕ) (r : ℝ) (L : Set (Paint K)) (d) (u : Q.Places) :
    (Q.socket x r L).root d u.u ⟶t z.loc X u.u.v

variable {z : Signal B i Q.S k v}
namespace Net

variable (a : Q.Net z)

abbrev rope (X x r L d) (u : Q.Places) :=
  (z.shine X (Q.ModeIndex u)).comp (a.into X x r L d u)

abbrev wire : Q.Principal where
  ob := z.ob
  see := z.see
  ins X x r L d u := (a.rope X x r L d u).L p

abbrev program : Program a.wire ((z.exams Q.J).L p) z.T where
  nom := z.nom
  paper := z.paper
  flash := z.flash


abbrev stack (X) (x : ℕ) (r : ℝ) (L : Set (Paint K)) (d : Holes) :
    Tide (z.parts X) Q.Places where
  G := (Q.socket x r L).Γ d
  C u := (Q.socket x r L).root d u.u
  load u := (Q.socket x r L).load d u.u x
  ins := a.rope X x r L d


lemma rich {X x r L d T} (h : (Q.socket x r L).Handle p T)
    (full : Surjective ((a.stack X x r L d).stack.f 1)) :
    (a.wire.harbor X x r L d).Rich :=
  (a.stack X x r L d).rich p (fun _ => h.tail_flat _ _ h.axis)
    (z.parts_flat _) full

/-- Coherent lifting at the daytime vertex. -/
private lemma loadable {R : Type} [Ring R] {X Y Z : Tower R}
    (f : X ⟶t Y) (g : Y ⟶t Z) (inj : ∀ m, Injective (f.f m))
    (z : Y.lim) (hz : ∀ m, ∃ x, f.f m x = Y.π m z)
    (p : ℕ) :
    ∃ x, (g.comp f).L p x = g.L p (Y.lim.inc p z) := by
  choose y hy using hz
  have comp : ∀ ⦃m n⦄ (e : m ≤ n), X.down e (y n) = y m := by
    intro m n e
    apply inj m
    rw [←f.down_f,hy,hy,down_π]
  have read : f.lim (X.thread y comp) = z := Y.ext hy
  refine ⟨X.lim.inc p (X.thread y comp),?_⟩
  rw [Hom.comp_L,LinearMap.comp_apply, f.L_inc, read]

abbrev shineDay (x : ↥Q.J) (u : Q.Places) :=
  a.into (.vertex x) x Q.b.C ∅ Q.day u

def Sunny (u : Q.Places) : Prop :=
  ∀ (x : ↥Q.J) m, Injective ((a.shineDay x u).f m) ∧
    (B.fil (digits p m I) (Fan.vertex x).test).tail u.u.v 0 ≤
      LinearMap.range ((a.shineDay x u).f m)


lemma right (g : Q.Cool ok) {w : ℕ → ℝ}
    (width : ∀ x ∈ Q.J, w x = 1) (dt : B.Detects w)
    (short : 16 * Q.b.τ < k)
    {l : ↥Q.S} {u} (lu : Q.ModeIndex u = l)
    (sun : a.Sunny u) :
    a.program.Right u (z.o.Reflected z.hs v z.hi Q.J l) where
  exam := z.exam dt g.card width g.ready short
  joint := z.joint
  day e ref := by
    subst l
    obtain ⟨t,ht,hi⟩ := ref
    constructor
    · exact congrArg Prod.fst hi
    intro x
    have e' := congrFun (congrArg Prod.snd hi) x
    obtain ⟨y,hy⟩ := loadable (a.shineDay x u)
      (z.shine (.vertex x) (Q.ModeIndex u)) (fun m => (sun x m).1) (t x)
      (fun m => (sun x m).2 (ht x m)) p
    exact ⟨y,hy.trans e'.symm⟩

variable {X Y : Fan} {x y r s L L' d d'} {u : Q.Places}

lemma stay (f : (Q.socket y s L).root d u.u ⟶t (Q.socket x r L').root d' u.u)
    (h : ∀ m w, (a.into X x r L' d' u).f m (f.f m w) =
      (a.into X y s L d u).f m w) (w) :
    a.wire.ins X x r L' d' u (f.L p w) = a.wire.ins X y s L d u w := by
  change (a.rope ..).L p _ = (a.rope ..).L p _
  apply stitch
  intro m v'
  exact congrArg ((z.shine X (Q.ModeIndex u)).f m) (h m v')

lemma across (le : X ≤ Y) (sh : X.Short k)
    (f : (Q.socket y s L).root d u.u ⟶t (Q.socket x r L').root d' u.u)
    (h : ∀ m w, (a.into X x r L' d' u).f m (f.f m w) =
      (B.switch (i.a m) (Fan.test_mono le)).loc _ ((a.into Y y s L d u).f m w)) (w) :
    a.wire.ins X x r L' d' u (f.L p w) =
      a.wire.see X Y (a.wire.ins Y y s L d u w) := by
  change (a.rope ..).L p _ = (z.send X Y).L p ((a.rope ..).L p _)
  apply square
  intro m v'
  exact (congrArg ((z.shine X (Q.ModeIndex u)).f m) (h m v')).trans
    (z.send_shine le sh _ m _).symm


end Net
end Bench


/-! Transferring a period equation, conditional on a projection
and a payment equation holding as well. -/

section Period
variable {R : Type} [Ring R]

lemma three_vanish {X A B C D : Tower R}
    (a : X ⟶t A) (b : X ⟶t B) (c : X ⟶t C) (d : X ⟶t D)
    (h : ∀ m x, a.f m x = 0 → b.f m x = 0 → c.f m x = 0 → d.f m x = 0)
    {p : ℕ} {x} (ha : a.L p x = 0) (hb : b.L p x = 0) (hc : c.L p x = 0) : d.L p x = 0 := by
  obtain ⟨y,rfl⟩ := (a.L_ker_exact p x).mp ha
  rw [←LinearMap.comp_apply, ←Hom.comp_L] at hb hc ⊢
  exact two_vanish (b.comp a.ker.incl) (c.comp a.ker.incl) (d.comp a.ker.incl) (fun m z => h m z.1 z.2) hb hc

lemma pair_exists {X Y : Tower R} {p : ℕ} (x : X.L p) (y : Y.L p) :
    ∃ z, (X.fst Y).L p z = x ∧ (X.snd Y).L p z = y := by
  obtain ⟨z,h⟩ := (prodL X Y p).surjective (x,y)
  rw [prodL_apply] at h
  exact ⟨z,congrArg Prod.fst h,congrArg Prod.snd h⟩


lemma period_pass {T X Y U V Z W P : Tower R}
    (nx : T ⟶t U) (ny : T ⟶t V)
    (px : X ⟶t U) (py : Y ⟶t V)
    (rx : X ⟶t Z) (ry : Y ⟶t Z)
    (paid : W ⟶t Z)
    (out : W ⟶t P) (ax : X ⟶t P) (ay : Y ⟶t P) (flash : T ⟶t P)
    (ok : ∀ m t x y w, px.f m x = nx.f m t → py.f m y = ny.f m t →
      paid.f m w = ry.f m y - rx.f m x →
      out.f m w = ay.f m y - ax.f m x + flash.f m t)
    (p : ℕ) (t x y w) (hx : px.L p x = nx.L p t) (hy : py.L p y = ny.L p t)
    (hw : paid.L p w = ry.L p y - rx.L p x) :
    out.L p w = ay.L p y - ax.L p x + flash.L p t := by
  obtain ⟨z,rfl,rfl⟩ := pair_exists x y
  obtain ⟨s,rfl,rfl⟩ := pair_exists t w
  obtain ⟨u,rfl,rfl⟩ := pair_exists z s
  let a := (X.prod Y).fst (T.prod W)
  let b := (X.prod Y).snd (T.prod W)
  let i := (X.fst Y).comp a
  let j := (X.snd Y).comp a
  let k := (T.fst W).comp b
  let l := (T.snd W).comp b


  have h := three_vanish (p := p) (x := u)
    (px.comp i - nx.comp k)
    (py.comp j - ny.comp k)
    (paid.comp l - (ry.comp j - rx.comp i))
    (out.comp l - (ay.comp j - ax.comp i + flash.comp k))
  simp only [Hom.sub_f,Hom.add_f,Hom.comp_f,Hom.sub_L,Hom.add_L,i,j,k,l,
    Hom.comp_L,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.comp_apply,
    sub_eq_zero] at h
  exact h (fun _ _ => ok _ _ _ _ _) hx hy hw

end Period


end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
