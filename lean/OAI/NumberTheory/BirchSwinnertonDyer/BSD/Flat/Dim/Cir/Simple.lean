module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Cir.SimOps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Rules
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Easy transformations

Passing from (unsigned) fake-test judgements to signed counting certificates.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Cir

open scoped Classical

variable {Ω α β γ I : Type} [View α] [View β] [View γ] {c d : ℕ}

namespace Oracle

@[expose] def fake (f : Oracle Ω Unit) : Fake Ω where
  bit s := f.run (fun ω _ => s ω) ()
  bit_const b := congrFun (f.const b) ()

lemma unit_sees (f : Oracle Ω Unit) (x : Ω → α) (a : α) :
    f.Sees (fun ω _ => x ω) (fun _ => a) ↔ f.fake.Sees x a :=
  ⟨fun h s hs => congrFun (h s hs) (), fun h s hs => funext (fun _ => h s hs)⟩

end Oracle

private noncomputable def testGate (r : Fin 3 → Ω → Bool) : Gate3 Unit where
  table _ b := if ∃ ω, ∀ i, b i = r i ω then 1 else 0
  small _ _ := by split <;> simp
  shift _ := ()
  mask _ := false
  allowed := Masks.no

private lemma testGate_eval (r : Fin 3 → Ω → Bool) (x : Fin 3 → Unit → Bool) :
    (testGate r).eval x = if ∃ ω, ∀ i, x i () = r i ω then 1 else 0 := by
  simp [Gate3.eval, Gate3.atLane, testGate]

lemma tests_charge {P : Fake Ω → Prop} {D : Fake Ω → Ω → Prop} (h : Tests c P D) :
    Charge c (fun _ => 1) (fun f => P f.fake) (fun f => D f.fake) := by
  obtain ⟨s,b,k⟩ := h
  have valid ω i : (testGate (s.sig i)).eval (fun j _ => s.sig i j ω) = 1 := by
    rw [testGate_eval, _root_.ite_eq_left ⟨ω,fun _ => rfl⟩]
  let a : Sheet Ω Unit :=
    { T := s.T
      gate := fun i => testGate (s.sig i)
      read := fun i j ω _ => s.sig i j ω
      actual := fun i ω => (valid ω i).symm ▸ one_ne_zero }
  refine ⟨a,b,funext (fun ω => Finset.prod_eq_one (fun i _ => valid ω i)),?_⟩
  intro f h
  have pass : s.pass f.fake := by
    intro i
    have := h i
    simp only [a,testGate_eval] at this
    split at this
    · assumption
    · contradiction
  obtain ⟨p,d⟩ := k _ pass
  refine ⟨p,?_⟩
  rintro ω hw _ ⟨i,j,rfl⟩
  exact funext fun _ => d ω hw i j

variable [Fintype Ω]

lemma Trace.reads {x : Ω → α} {v : Ω → ℚ}
    (F : Trace c x v) {y : Ω → β} (k : Reads d x y) : Trace (c+d) y v := by
  have H : Trace (c+d) y (fun ω => v ω * 1) :=
    Frame.change F id Function.injective_id (tests_charge k)
      (fun f hf ω h =>
        let a := (f.unit_sees ..).mp h
        ⟨ω,rfl,(f.unit_sees ..).mpr (hf _ a),a⟩)
  simpa using H

namespace Simple

variable {x : α → ℚ}

lemma map_runs [Fintype α] [DecidableEq β] (h : Easy c x)
    {u : α → β} (w : Runs d u) :
    Easy (c+d) (fun b ↦ ∑ a, if u a = b then x a else 0) := by
  obtain ⟨_,_,r,v,F,rfl⟩ := easy_frame.mp h
  exact easy_frame.mpr ⟨_,_,_,_,F.reads (w.reads r),mass_map r v u⟩

lemma sum_right [Fintype β] {z : α × β → ℚ} (h : Easy c z) :
    Easy c (fun a ↦ ∑ b, z (a,b)) := by
  obtain ⟨_,_,r,v,F,rfl⟩ := easy_frame.mp h
  refine easy_frame.mpr ⟨_,_,_,_,F.reads (.wired r Wired.id.fst),
    mass_hidden r v Prod.fst Prod.snd Prod.mk ?_⟩
  simp [Prod.ext_iff,and_comm]

lemma reindex_runs (h : Easy c x) (e : α ≃ β) (w : Runs d (fun a ↦ e a)) :
    Easy (c+d) (fun b ↦ x (e.symm b)) := by
  obtain ⟨_,_,r,v,F,rfl⟩ := easy_frame.mp h
  exact easy_frame.mpr ⟨_,_,_,_,F.reads (w.reads _),mass_fiber r v _ _ (by simp [Equiv.eq_symm_apply])⟩

/-- Filter via wired equality on computed fields. -/
lemma filters (h : Easy c x)
    {m : α → γ} (k : Runs d m) {u v : γ → β} (hu : Wired u) (hv : Wired v)
    (p : α → Prop) [DecidablePred p] (eq : ∀ a, p a ↔ u (m a) = v (m a)) :
    Easy (c+d) (fun a : {a // p a} => x a.1) ∧
    Easy (c+d) (fun a => if p a then x a else 0) := by
  obtain ⟨W,_,r,w,F,rfl⟩ := easy_frame.mp h
  have G := F.reads (k.reads r).both
  let T := {ω // p (r ω)}
  have H : Trace (c+d) (fun t : T => r t.1) (fun t => w t.1) :=
    (Frame.keep G (hu.comp Wired.id.snd) (hv.comp Wired.id.snd)
      (fun ω => by simp [funext_iff,eq])).map Wired.id.fst
  let a (t : T) : {a // p a} := ⟨r t.1,t.2⟩
  have q : Reads 0 (fun t : T => r t.1) a := by
    refine Tests.free ?_
    rintro f t ht _ ⟨s,hs,rfl⟩
    exact ht s hs
  exact ⟨easy_frame.mpr ⟨_,_,_,_,H.reads q,mass_restrict r w p Subtype.val
    (·.property) a (by simp [Subtype.ext_iff,a])⟩,
    easy_frame.mpr ⟨_,_,_,_,H,mass_filter r w p⟩⟩

lemma filters_eq [DecidableEq β] (h : Easy c x)
    {u v : α → β} (hu : Wired u) (hv : Wired v) :
    Easy c (fun a : {a // u a = v a} ↦ x a.1) ∧
    Easy c (fun a ↦ if u a = v a then x a else 0) :=
  filters h (Reads.id id) hu hv _ (fun _ => .rfl)

lemma filters_runs (h : Easy c x) {p : α → Prop} [DecidablePred p]
    (w : Runs d (fun a ↦ decide (p a))) :
    Easy (c+d) (fun a : {a // p a} => x a.1) ∧
    Easy (c+d) (fun a => if p a then x a else 0) :=
  filters h w Wired.id (.const true) p (by simp)

lemma count (bound : Fintype.card Ω ≤ 2^c)
    (key : Ω → β) (inj : Function.Injective key) (out : Ω → α)
    (t : Tests c (fun f ↦ ∃ ω, f.Sees key (key ω) ∧ f.Sees out (out ω))
      (fun f ω ↦ f.Sees key (key ω) ∧ f.Sees out (out ω))) [DecidableEq α] :
    Easy c (fun a ↦ ∑ ω, if out ω = a then 1 else 0) := by
  have F : Trace c out (fun _ => 1) := by
    refine Frame.build (tests_charge t) (fun ω _ => key ω)
      (fun _ _ h => inj (congrFun h ())) (by simpa) ?_
    rintro f ⟨ω,h,k⟩
    exact ⟨ω,(f.unit_sees ..).mpr h,(f.unit_sees ..).mpr k,h,k⟩
  refine easy_frame.mpr ⟨_,_,_,_,F,?_⟩
  funext a; unfold mass; congr; ext; congr

lemma zero : Easy 0 (fun _ : α ↦ (0:ℚ)) := by
  have k := count (Ω := Empty) (c := 0) (by simp) (fun _ => ())
    (fun a => a.elim) (Empty.elim (C := α))
    (Tests.free (fun f => by
      have h := f.bit_const false
      rw [show (fun _ : Empty => false) = fun _ => true from funext (fun i => i.elim),
        f.bit_const] at h
      contradiction))
  simpa using k

lemma point (a : α) [DecidableEq α] : Easy 0 (fun b ↦ if a = b then 1 else 0) := by
  simpa using count (Ω := Unit) (c := 0) (by simp) id Function.injective_id (fun _ => a)
    (Tests.free (fun f => ⟨(),f.sees_const (),f.sees_const a⟩))

lemma bool : Easy 1 (fun _ : Bool ↦ (1:ℚ)) := by
  convert count (Ω := Bool) (c := 1) (by simp) id Function.injective_id id
    (Tests.mono (c := 0) (Tests.free (fun f => ⟨f id,by simp⟩)) (by decide)) using 1
  funext a; cases a <;> simp

private def sign : Gate3 Unit where
  table _ b := if b 0 then -1 else 1
  small _ _ := by split <;> simp
  shift _ := ()
  mask _ := false
  allowed := Masks.no

lemma mulSign (h : Easy c x) {s : α → Bool} (w : Wired s) :
    Easy (c+1) (fun a ↦ if s a then -x a else x a) := by
  rw [easy_iff] at *
  simpa [Gate3.eval, Gate3.atLane, sign, mul_ite] using
    gates h (fun _ : Unit => sign) (fun _ a _ => s a) (fun _ => Wired.pi (fun _ => w))

lemma extend_count (h : Easy c x)
    (input : Ω → α) (key : Ω → γ) (out : Ω → β)
    (bound : ∀ a, Nat.card {ω // input ω = a} ≤ 2^d)
    (inj : Function.Injective (fun ω ↦ (input ω, key ω, out ω)))
    (t : Tests d
      (fun f ↦ ∀ a, f.Sees input a → ∃ ω, input ω = a ∧ f.Sees key (key ω) ∧ f.Sees out (out ω))
      (fun f ω ↦ f.Sees input (input ω) ∧ f.Sees key (key ω) ∧ f.Sees out (out ω)))
    [DecidableEq β] :
    Easy (c+d) (fun b ↦ ∑ ω, if out ω = b then x (input ω) else 0) := by
  obtain ⟨W,_,r,v,F,rfl⟩ := easy_frame.mp h
  let T := (w : W) × {ω // input ω = r w}
  let p (i : T) := i.2.val
  have n : Fintype.card T ≤ 2 ^ ((c+d)*Fintype.card Unit) := by
    have s := F.1
    rw [Fintype.card_unit,mul_one] at s ⊢
    rw [Fintype.card_sigma, pow_add]
    calc
      _ ≤ ∑ _ : W, 2^d := Finset.sum_le_sum fun w _ => by simpa using bound (r w)
      _ ≤ _ := by simpa using Nat.mul_le_mul_right (2^d) s
  obtain ⟨κ,_,k,ik,a⟩ := Frame.claim F
  let code (i : T) l := (k i.1 l,key (p i),out (p i))
  have ic : Function.Injective code := by
    rintro ⟨w,ω⟩ ⟨w',ω'⟩ e
    have ww := ik (show k w = k w' from funext fun l => (Prod.mk.inj (congrFun e l)).1)
    subst w'
    have oo : ω = ω' := Subtype.ext (inj (Prod.ext
      (ω.property.trans ω'.property.symm) (Prod.mk.inj (congrFun e ())).2))
    rw [oo]
  have G : Trace (c+d) (fun i => out (p i)) (fun i => v i.1 * 1) := by
    refine Frame.build ((a.pull Sigma.fst).and ((tests_charge t).pull p)) code ic n ?_
    rintro f ⟨⟨w,hk,hx⟩,h⟩
    have ix : f.Sees (fun i _ => input (p i)) (fun _ => r w) := by
      simp_rw [show ∀ i, input (p i) = r i.1 from fun i => i.2.property]
      exact hx
    obtain ⟨ω,e,hq,hz⟩ := h (r w) ((f.unit_sees ..).mp ix)
    have q := (f.unit_sees (fun i => key (p i)) (key ω)).mpr hq
    have z := (f.unit_sees (fun i => out (p i)) (out ω)).mpr hz
    change f.Sees (fun i => k i.1) (k w) at hk
    refine ⟨⟨w,ω,e⟩, hk.pair (q.pair z), z, hk, ?_,hq,hz⟩
    change (f.push p).fake.Sees input (input ω)
    rw [e]
    exact (f.unit_sees ..).mp ix
  refine easy_frame.mpr ⟨_,_,_,_,G,?_⟩
  funext b
  simp_rw [mass, Finset.ite_sum_zero]
  rw [Finset.sum_comm,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun w _ => Eq.symm ?_
  refine Fintype.sum_of_injective _ Subtype.val_injective _ _ ?_ ?_
  · intro ω h
    have e : input ω ≠ r w := fun e => h ⟨⟨ω,e⟩,rfl⟩
    simp [Ne.symm e]
  · rintro ⟨ω,e⟩; simp [p,e]

end Simple
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Cir
