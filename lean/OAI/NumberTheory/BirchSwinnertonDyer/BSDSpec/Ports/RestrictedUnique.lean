module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Restricted
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Disk.Linear

/-!
# The restricted torsion prescription is single valued

Elementary; this uses just the axioms in the specification.
Also proves uniqueness of emitting operators (both prescriptions).
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSDSpec.Ports
open Laurent

variable {P : Plaza} {L : Alphabet P} {B : Board L ℂ} {D : Dock B}

namespace Restricted

private theorem basket_ext {I : Type} {Y : I → B.C} {Z}
    {f g : Z ⟶ B.basket Y} (h : ∀ i, f ≫ B.proj Y i = g ≫ B.proj Y i) : f = g := by
  have := L.faithful
  apply B.draw.map_injective
  apply L.F.map_injective
  ext U x
  refine B.separates Y _ _ (fun i => ?_)
  have e := congrArg (fun m => L.F.map (B.draw.map m)) (h i)
  simp only [Functor.map_comp] at e
  exact congrArg (fun f => f.hom.app U x) e

private theorem cancel {X Y Z : B.C} {f g : X ⟶ Y} {w : Y ⟶ Z} {a : ℝ}
    (h : f ≫ ((Real.exp a : ℂ) • w) = g ≫ ((Real.exp a : ℂ) • w)) : f ≫ w = g ≫ w := by
  rw [Linear.comp_smul, Linear.comp_smul] at h
  exact smul_right_injective _ (by simp) h

end Restricted

open Restricted

public theorem Dock.Emits.unique {X Y : D.Obj} {f : X ⟶ Y} {s t n}
    {A A' : D.lane X ⟶ D.lane Y}
    (h : D.Emits f s t n A) (h' : D.Emits f s t n A') : A = A' :=
  basket_ext fun i => cancel ((h i).unique (h' i))

namespace Disk

variable {C : Canvas B}

public theorem Gauged.unique {X Y : D.Obj} {f : X ⟶ Y} {s t}
    {U V : C.C} {x : C.base U = D.lane X} {y : C.base V = D.lane Y}
    {A A' : U ⟶ V}
    (h : Gauged s t x y f A) (h' : Gauged s t x y f A') : A = A' := by
  refine C.inj U V (funext fun n => ?_)
  rw [← cancel_mono (eqToHom y), ← cancel_epi (eqToHom x.symm)]
  exact basket_ext fun i => cancel ((h n i).unique (h' n i))

public theorem FixedPair.unique {Q : Pair D} {q} {A A' : BPair C.C}
    (h : FixedPair Q C q A) (h' : FixedPair Q C q A') : A = A' := by
  obtain ⟨R,a,b,c,p,_⟩ := A
  obtain ⟨R',a',b',c',p',_⟩ := A'
  obtain rfl : R = R' := funext fun i => C.base.injective ((h.lanes i).trans (h'.lanes i).symm)
  obtain rfl : a = a' := funext fun i => (h.a i).unique (h'.a i)
  obtain rfl : b = b' := funext fun i => (h.b i).unique (h'.b i)
  obtain rfl : c = c' := funext fun i => (h.c i).unique (h'.c i)
  obtain rfl : p = p' := funext fun i => (h.p i).unique (h'.p i)
  rfl

end Disk

namespace Restricted

private theorem ext_gauge {X : P.Δ} {g g' : BanGauge L ℂ X}
    (s : g.scalar = g'.scalar) (b : @BanGauge.ball _ _ _ _ _ g = @BanGauge.ball _ _ _ _ _ g') :
    g = g' := by
  cases g; cases g'
  cases s; cases b; rfl

/-- Transporting gauges to a common domain: monicity lets scalar
equivariance determine the scalar action. -/
private def Induces {V W : P.Δ} (v : BanGauge L ℂ V) (w : BanGauge L ℂ W) (i : V ⟶ W) : Prop :=
  (∀ c, v.scalar c ≫ i = i ≫ w.scalar c) ∧
  (∀ r U (x : Sec L V U), v.ball r x ↔ w.ball r (readout L i x))

private theorem same_gauge {V V' W : P.Δ} {v : BanGauge L ℂ V} {v' : BanGauge L ℂ V'}
    {w : BanGauge L ℂ W} {i : V ⟶ W} {i' : V' ⟶ W} {S : Subobject W}
    (h : Induces v w i) (h' : Induces v' w i')
    (e : V = S) (e' : V' = S)
    (s : i = eqToHom e ≫ S.arrow) (s' : i' = eqToHom e' ≫ S.arrow) :
    (⟨V,v⟩ : Σ X : P.Δ, BanGauge L ℂ X) = ⟨V',v'⟩ := by
  subst V V'
  subst i i'
  simp only [eqToHom_refl,Category.id_comp] at h h'
  have : v = v' := by
    apply ext_gauge
    · exact RingHom.ext fun c => (cancel_mono S.arrow).mp ((h.1 c).trans (h'.1 c).symm)
    · funext r U x
      exact propext ((h.2 r U x).trans (h'.2 r U x).symm)
  subst v'; rfl

private theorem equivariant {X Y : B.C} (f : X ⟶ Y) (c) :
    (B.gauge X).scalar c ≫ B.draw.map f = B.draw.map f ≫ (B.gauge Y).scalar c := by
  rw [← B.draw_scalar, ← B.draw_scalar, ← B.draw.map_comp, ← B.draw.map_comp,
    Linear.smul_comp,Linear.comp_smul,Category.id_comp,Category.comp_id]

section
variable {X : D.Obj} {f : X ⟶ X}
variable {K K' : B.C} {ι : K ⟶ D.lane X}

public theorem Fixed.obj_eq {ι' : K' ⟶ D.lane X}
    (h : Fixed f ι) (h' : Fixed f ι') : K = K' := by
  obtain ⟨A,op,⟨e,s⟩,u⟩ := h
  obtain ⟨A',op',⟨e',s'⟩,u'⟩ := h'
  obtain rfl := op.unique op'
  exact B.display.1 (same_gauge ⟨equivariant _,u⟩ ⟨equivariant _,u'⟩ e e' s s')

public theorem Fixed.unique {ι' : K ⟶ D.lane X}
    (h : Fixed f ι) (h' : Fixed f ι') : ι = ι' := by
  obtain ⟨A,op,⟨e,s⟩,_⟩ := h
  obtain ⟨A',op',⟨e',s'⟩,_⟩ := h'
  obtain rfl := op.unique op'
  exact B.draw.map_injective (s.trans s'.symm)

public theorem Fixed.mono (h : Fixed f ι) : Mono ι := by
  obtain ⟨_,_,⟨_,s⟩,_⟩ := h
  have : Mono (B.draw.map ι) := by rw [s]; infer_instance
  constructor
  intro _ a b e
  apply B.draw.map_injective
  rw [← cancel_mono (B.draw.map ι), ← B.draw.map_comp, ← B.draw.map_comp, e]

end

variable {Q : Pair D} {f : ∀ n, Q.R n ⟶ Q.R n}
variable {K : ℤ → B.C} {ι : ∀ n, K n ⟶ D.lane (Q.R n)}

private theorem row {a : ℤ → ℤ} {b : ZMod 2 → ZMod 2}
    (w : ∀ n : ℤ, ↑(a n) = b n) (sa : Function.Surjective a) (ib : Function.Injective b)
    (F : ∀ n, Q.R n ⟶ Q.R (a n)) {g g' : ∀ i, parity K i ⟶ parity K (b i)}
    (hι : ∀ n, Mono (ι n))
    (h : ∀ n : ℤ, Read Q ι rfl (w n) (F n) (g n)) (h' : ∀ n : ℤ, Read Q ι rfl (w n) (F n) (g' n)) :
    g = g' := by
  funext i
  apply basket_ext
  rintro ⟨m,k⟩
  obtain ⟨n,rfl⟩ := sa m
  obtain rfl : (n : ZMod 2) = i := ib ((w n).symm.trans k)
  obtain ⟨A,op,s⟩ := h n
  obtain ⟨A',op',s'⟩ := h' n
  obtain rfl := op.unique op'
  rw [← cancel_mono (ι (a n)),Category.assoc,Category.assoc]
  exact s.trans s'.symm

private theorem grid_ext {X} {g g' : Grid B X}
    (a : g.a = g'.a) (b : g.b = g'.b) (c : g.c = g'.c) (p : g.p = g'.p) : g = g' := by
  cases g; cases g'
  cases a; cases b; cases c; cases p; rfl

public theorem Fold.unique {g g'} (hι : ∀ n, Mono (ι n))
    (h : Fold Q ι g) (h' : Fold Q ι g') : g = g' := by
  have w (n : ℤ) : (↑(n+1) : ZMod 2) = n+1 := by simp
  have v (n : ℤ) : (↑(n+1+1) : ZMod 2) = n+1+1 := by simp
  have s := add_right_surjective (1 : ℤ)
  have i := add_left_injective (1 : ZMod 2)
  exact grid_ext
    (row w s i Q.a hι (fun n => (h n).2.1) (fun n => (h' n).2.1))
    (row v (s.comp s) (i.comp i) Q.b hι (fun n => (h n).2.2.1) (fun n => (h' n).2.2.1))
    (row w s i Q.c hι (fun n => (h n).2.2.2) (fun n => (h' n).2.2.2))
    (row (fun _ => rfl) Function.surjective_id Function.injective_id Q.p hι
      (fun n => (h n).1) (fun n => (h' n).1))

public theorem unique {τ τ'} (h : Restricted Q f τ) (h' : Restricted Q f τ') : τ = τ' := by
  obtain ⟨K,ι,i,g,r,t⟩ := h
  obtain ⟨K',ι',i',g',r',t'⟩ := h'
  obtain rfl : K = K' := funext fun n => (i n).obj_eq (i' n)
  obtain rfl : ι = ι' := funext fun n => (i n).unique (i' n)
  obtain rfl := Fold.unique (fun n => (i n).mono) r r'
  obtain ⟨s,u⟩ := t.2.2.1
  exact tendsto_nhds_unique (t.2.2.2 s u).2 (t'.2.2.2 s u).2

end Restricted

end BSDSpec.Ports

end OAI.NumberTheory.BirchSwinnertonDyer
