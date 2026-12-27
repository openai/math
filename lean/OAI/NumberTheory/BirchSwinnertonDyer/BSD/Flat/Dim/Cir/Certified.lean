module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Sim
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Certified witnesses

The SIMD calculus uses an auxiliary judgement `Charge`: as with Tests,
expend gates to ensure a law about fakes, and agreement with honest witnesses
under a premise. Now with signs too.

`Frame` = a legitimate Sim certificate over given worlds, labels and weights.
To build one, suffice to have a Charge ensuring that for every passing
fake there is some actual world with
* full agreement on the labels,
* full agreement on some additional Key of our choice that separates the worlds,
* the Charge premise for agreement.
And a Frame returns such a Charge, just agreeing on labels and key.

Thus we aim to reconstruct honest worlds from passing fakes (without
getting specific about agreement on the signals in gates).
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Cir

variable {Ω Θ L I : Type} {c d : ℕ} {α β : Type} [View α] [View β]

namespace Oracle

@[expose] def push (f : Oracle Ω L) (p : Ω → Θ) : Oracle Θ L where
  run s := f.run (fun ω => s (p ω))
  const := f.const

/-- Fake reading is a. -/
@[expose] def Sees (f : Oracle Ω L) (x : Ω → L → α) (a : L → α) : Prop :=
  ∀ s, Obs s → f.run (fun ω l => s (x ω l)) = fun l => s (a l)

variable {f : Oracle Ω L} {x : Ω → L → α} {a b : L → α}

lemma Sees.unique (h : f.Sees x a) (k : f.Sees x b) : a = b :=
  funext fun l => View.separate fun s hs => congrFun ((h s hs).symm.trans (k s hs)) l

lemma Sees.map (h : f.Sees x a) {u : α → β} (w : Wired u) :
    f.Sees (fun ω l => u (x ω l)) (fun l => u (a l)) := by
  intro s hs
  rcases w s hs with k | ⟨b,hb⟩
  · exact h _ k
  · simp_rw [hb]
    exact f.const _

lemma Sees.pair (h : f.Sees x a) {y : Ω → L → β} {v : L → β} (k : f.Sees y v) :
    f.Sees (fun ω l => (x ω l,y ω l)) (fun l => (a l,v l)) := by
  rintro _ (⟨s,hs,rfl⟩|⟨s,hs,rfl⟩)
  · exact h s hs
  · exact k s hs

lemma Sees.pi {δ : I → Type} [∀ i, View (δ i)] {y : Ω → L → ∀ i, δ i} {v : L → ∀ i, δ i}
    (h : ∀ i, f.Sees (fun ω l => y ω l i) (fun l => v l i)) :
    f.Sees y v := by
  rintro _ ⟨i,s,hs,rfl⟩; exact h i s hs

end Oracle

variable [Masks L] [AddMonoid L] [Fintype L] {x : Ω → L → α} {v : Ω → ℚ}
variable {P : Oracle Ω L → Prop} {D : Oracle Ω L → Ω → Prop}

open Fintype

@[expose] def Charge (c : ℕ) (v : Ω → ℚ) (P : Oracle Ω L → Prop) (D : Oracle Ω L → Ω → Prop) : Prop :=
  ∃ s : Sheet Ω L, s.size ≤ c ∧ s.sign = v ∧ ∀ f, s.pass f →
    P f ∧ ∀ ω, D f ω → f.agrees s.ports ω

namespace Charge

theorem nil : Charge 0 (fun _ => 1) (fun _ : Oracle Ω L => True) (fun _ _ => True) := by
  let s : Sheet Ω L :=
    { T := Empty, gate := Empty.elim, read := Empty.elim, actual := by intro i; cases i }
  refine ⟨s,by simp [s,Sheet.size],by simp [Sheet.sign,s,funext_iff],fun f _ => ⟨trivial,?_⟩⟩
  rintro _ _ _ ⟨i,_⟩; cases i

theorem pull (h : Charge c v P D) (p : Θ → Ω) :
    Charge c (fun t => v (p t)) (fun f => P (f.push p)) (fun f t => D (f.push p) (p t)) := by
  obtain ⟨s,hs,rfl,k⟩ := h
  let a : Sheet Θ L :=
    { T := s.T, gate := s.gate, read := fun i j t => s.read i j (p t),
      actual := fun i t => s.actual i (p t) }
  refine ⟨a,hs,rfl,fun f hf => ?_⟩
  obtain ⟨k,g⟩ := k (f.push p) hf
  refine ⟨k,?_⟩
  rintro t hd _ ⟨i,j,rfl⟩; exact g _ hd _ ⟨i,j,rfl⟩

theorem and (h : Charge c v P D) {w Q E} (k : Charge d w Q E) :
    Charge (c+d) (fun ω => v ω * w ω) (fun f => P f ∧ Q f) (fun f ω => D f ω ∧ E f ω) := by
  obtain ⟨s,hs,rfl,h⟩ := h
  obtain ⟨t,ht,rfl,k⟩ := k
  let a : Sheet Ω L :=
    { T := s.T ⊕ t.T, gate := Sum.elim s.gate t.gate, read := Sum.elim s.read t.read
      actual := by rintro (i|i); exact s.actual i; exact t.actual i }
  refine ⟨a,?_,?_,fun f hf => ?_⟩
  · simpa [Sheet.size,a] using Nat.add_le_add hs ht
  · funext ω; simp [Sheet.sign,a,Fintype.prod_sum_type]
  obtain ⟨m,n⟩ := h f (fun i => hf (.inl i))
  obtain ⟨p,q⟩ := k f (fun i => hf (.inr i))
  refine ⟨⟨m,p⟩,?_⟩
  rintro ω e _ ⟨(i|i),j,rfl⟩
  · exact n _ e.1 _ ⟨i,j,rfl⟩
  · exact q _ e.2 _ ⟨i,j,rfl⟩

theorem all [Fintype I] {m : I → ℕ} {g : I → Ω → ℚ}
    {Q : I → Oracle Ω L → Prop} {E : I → Oracle Ω L → Ω → Prop}
    (h : ∀ i, Charge (m i) (g i) (Q i) (E i)) :
    Charge (∑ i, m i) (fun ω => ∏ i, g i ω) (fun f => ∀ i, Q i f) (fun f ω => ∀ i, E i f ω) := by
  choose s b z k using h
  let a : Sheet Ω L :=
    { T := (i : I) × (s i).T
      gate := fun i => (s i.1).gate i.2
      read := fun i => (s i.1).read i.2
      actual := fun i => (s i.1).actual i.2 }
  refine ⟨a,?_,?_,fun f hf => ?_⟩
  · simp only [a,Sheet.size,card_sigma]
    exact Finset.sum_le_sum fun i _ => b i
  · simp_rw [← z]
    funext ω; simp [Sheet.sign,a,Fintype.prod_sigma]
  have good i := k i f (fun t => hf ⟨i,t⟩)
  refine ⟨fun i => (good i).1,?_⟩
  rintro ω e _ ⟨⟨i,t⟩,j,rfl⟩
  exact (good i).2 _ (e i) _ ⟨t,j,rfl⟩

end Charge

variable [Fintype Ω]

@[expose] def Frame (c : ℕ) (x : Ω → L → α) (v : Ω → ℚ) : Prop :=
  card Ω ≤ 2 ^ (c * card L) ∧ ∃ film : Film Ω L,
    film.sheet.size ≤ c ∧ film.sheet.sign = v ∧
    ∀ s, Obs s → (fun ω l => s (x ω l)) ∈ film.ports

namespace Frame

theorem mono (h : Frame c x v) (l : c ≤ d) : Frame d x v :=
  let ⟨n,f,s,k⟩ := h
  ⟨n.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ l)), f,s.trans l,k⟩

theorem build (h : Charge c v P D) (key : Ω → L → β) (inj : Function.Injective key)
    (size : card Ω ≤ 2 ^ (c * card L))
    (good : ∀ f, P f → ∃ ω, f.Sees key (key ω) ∧ f.Sees x (x ω) ∧ D f ω) :
    Frame c x v := by
  obtain ⟨s,b,hv,g⟩ := h
  let r : Ports Ω L :=
    {q | q ∈ s.ports ∨
      (∃ u, Obs u ∧ q = fun ω l => u (key ω l)) ∨
      (∃ u, Obs u ∧ q = fun ω l => u (x ω l))}
  have cert f (hf : s.pass f) : ∃! ω, f.agrees r ω := by
    obtain ⟨p,a⟩ := g f hf
    obtain ⟨ω,hk,hx,d⟩ := good f p
    refine ⟨ω,?_,?_⟩
    · rintro _ (t|⟨u,h,rfl⟩|⟨u,h,rfl⟩)
      · exact a _ d _ t
      · exact hk _ h
      · exact hx _ h
    · intro ω' e
      have k : f.Sees key (key ω') := fun u h => e _ (.inr (.inl ⟨u,h,rfl⟩))
      exact inj (k.unique hk)
  exact ⟨size, ⟨s,r,fun _ => Or.inl,cert⟩, b,hv,fun u h => .inr (.inr ⟨u,h,rfl⟩)⟩

theorem claim (h : Frame c x v) :
    ∃ (κ : Type) (_ : View κ) (key : Ω → L → κ), Function.Injective key ∧
      Charge c v (fun f => ∃ ω, f.Sees key (key ω) ∧ f.Sees x (x ω))
        (fun f ω => f.Sees key (key ω)) := by
  obtain ⟨_,F,b,hv,hx⟩ := h
  let key ω l (p : F.ports) := p.val ω l
  refine ⟨_, inferInstance, key, ?_, F.sheet,b,hv,?_⟩
  · intro ω w he
    apply (F.cert (honest ω) (fun t => F.sheet.actual t ω)).unique (fun _ _ => rfl)
    intro q hq
    exact funext fun l => congrFun (congrFun he l) ⟨q,hq⟩
  · intro f hf
    obtain ⟨ω,k,_⟩ := F.cert f hf
    refine ⟨⟨ω,?_,fun u h => k _ (hx _ h)⟩,?_⟩
    · rintro _ ⟨p,_,rfl,rfl⟩
      exact k _ p.2
    · intro w kw q hq
      exact kw _ ⟨⟨q,F.uses hq⟩,_,rfl,rfl⟩

variable [Fintype Θ] {y : Θ → L → β}

/-- Subpromise plus new tests. Must pull decoding through. -/
theorem change (h : Frame c x v) (p : Θ → Ω) (hp : Function.Injective p)
    {w : Θ → ℚ} {Q : Oracle Θ L → Prop} {E : Oracle Θ L → Θ → Prop}
    (k : Charge d w Q E)
    (next : ∀ f, Q f → ∀ ω, f.Sees (fun t => x (p t)) (x ω) →
      ∃ t, p t = ω ∧ f.Sees y (y t) ∧ E f t) :
    Frame (c+d) y (fun t => v (p t) * w t) := by
  obtain ⟨κ,_,key,inj,g⟩ := h.claim
  refine build ((g.pull p).and k) _ (inj.comp hp)
    ((card_le_of_injective p hp).trans (h.mono (show c ≤ c+d by omega)).1) ?_
  rintro f ⟨⟨ω,hk,hx⟩,q⟩
  obtain ⟨t,rfl,hy,e⟩ := next f q ω hx
  exact ⟨t,hk,hy,hk,e⟩

theorem trim (h : Frame c x v) (p : Θ → Ω) (hp : Function.Injective p)
    (next : ∀ (f : Oracle Θ L) ω, f.Sees (fun t => x (p t)) (x ω) →
      ∃ t, p t = ω ∧ f.Sees y (y t)) :
    Frame c y (fun t => v (p t)) := by
  simpa using h.change (y := y) p hp Charge.nil (fun f _ ω k => by simpa using next f ω k)

theorem map (h : Frame c x v) {u : α → β} (w : Wired u) :
    Frame c (fun ω l => u (x ω l)) v :=
  h.trim id Function.injective_id (fun _ _ k => ⟨_,rfl,k.map w⟩)

end Frame

-- `mass` = signed weight distributed according to labels.

open scoped Classical

variable {A : Type}

@[expose] noncomputable def mass (r : Ω → A) (v : Ω → ℚ) (a : A) : ℚ :=
  ∑ ω, if r ω = a then v ω else 0

theorem sim_frame {z : (L → α) → ℚ} : Sim c z ↔
    ∃ (Ω : Type) (_ : Fintype Ω) (x : Ω → L → α) (v : Ω → ℚ),
      Frame c x v ∧ z = mass x v := by
  rw [sim_iff]
  constructor
  · rintro ⟨Ω,i,F,x,b,n,p,h⟩
    exact ⟨Ω,i,x,F.sheet.sign, ⟨n,F,b,rfl,p⟩,funext (fun a => (h a).trans (by unfold mass; congr; ext; congr))⟩
  · rintro ⟨Ω,i,x,v,⟨n,F,b,rfl,p⟩,rfl⟩
    exact ⟨Ω,i,F,x,b,n,p,fun _ => by unfold mass; congr; ext; congr⟩

theorem Frame.sim (h : Frame c x v) : Sim c (mass x v) :=
  sim_frame.mpr ⟨_,_,_,_,h,rfl⟩

@[expose] def Trace (c : ℕ) (x : Ω → α) (v : Ω → ℚ) : Prop :=
  Frame c (fun ω (_ : Unit) => x ω) v

theorem unit_all (P : Unit → Prop) : (∀ i, P i) ↔ P () :=
  ⟨fun h => h _, fun h _ => h⟩

theorem easy_frame {z : α → ℚ} : Easy c z ↔
    ∃ (Ω : Type) (_ : Fintype Ω) (x : Ω → α) (v : Ω → ℚ),
      Trace c x v ∧ z = mass x v := by
  rw [easy_iff,sim_frame]
  constructor
  · rintro ⟨Ω,i,x,v,h,k⟩
    refine ⟨Ω,i,(fun ω => x ω ()),v,h,?_⟩
    funext a
    simpa [mass, funext_iff, unit_all] using congrFun k (fun _ => a)
  · rintro ⟨Ω,i,x,v,h,rfl⟩
    refine ⟨Ω,i,_,v,h,?_⟩
    funext a; simp [mass, funext_iff, unit_all]

theorem Trace.easy {x : Ω → α} (h : Trace c x v) : Easy c (mass x v) :=
  easy_frame.mpr ⟨_,_,_,_,h,rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Cir
