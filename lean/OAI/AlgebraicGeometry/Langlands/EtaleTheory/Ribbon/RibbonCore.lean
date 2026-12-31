module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Ink
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Ribbon

/-!
# Ribbon assembly across exponents
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory Function

namespace Ribbon

/-- It suffices for the system of quotients to be eventually isomorphisms,
with the test maps then determining all earlier stages. -/
private lemma eventual_desc {A : ℕ → Ab} {B : Ab} {C : Type 1} [AddCommGroup C] (eval : ∀ n, A n →+ B)
    (h : ∃ n, ∀ m ≥ n, Bijective (eval m)) (op : ∀ n, A n →+ C)
    (compat : ∀ n x, ∃ y, eval (n+1) y = eval n x ∧ op (n+1) y = op n x) :
    ∃ f : B →+ C, ∀ n x, f (eval n x) = op n x := by
  obtain ⟨n,hn⟩ := h
  have ascend (i : ℕ) (x) (m) (le : i ≤ m) :
      ∃ y, eval m y = eval i x ∧ op m y = op i x := by
    induction m, le using Nat.le_induction with
    | base => exact ⟨x,rfl,rfl⟩
    | succ m _ ih =>
      obtain ⟨y,e,t⟩ := ih
      obtain ⟨z,a,b⟩ := compat m y
      exact ⟨z,a.trans e,b.trans t⟩
  let e := AddEquiv.ofBijective _ (hn n le_rfl)
  refine ⟨(op n).comp e.symm.toAddMonoidHom,fun i x => ?_⟩
  obtain ⟨y,a,b⟩ := ascend i x _ (le_max_left i n)
  obtain ⟨z,c,d⟩ := ascend n (e.symm (eval i x)) _ (le_max_right i n)
  cases (hn _ (le_max_right ..)).1 (c.trans ((e.apply_symm_apply _).trans a.symm))
  exact d.symm.trans b

variable {X P U Z : Spc} {ℓ : ℕ} [Fact ℓ.Prime]
variable {j : U ⟶ X} {f : P ⟶ X} {i : Z ⟶ P}

/-- Assemble ribbon actions, via the twist. -/
structure Batch (ℓ : ℕ) [Fact ℓ.Prime] (i : Z ⟶ P) (f : P ⟶ X) where
  a (n : ℕ) : Ink i (ℓ^(n+1))
  b (n : ℕ) : Mu.Basis P (ℓ^(n+1))
  step (n : ℕ) :
    (Mu.down P (pow_dvd_pow ℓ (Nat.le_succ _))).R.cycles 2 (a (n+1)).z = (a n).z
  down (n : ℕ) :
    (b (n+1)).down (pow_dvd_pow ℓ (Nat.le_succ _)) = b n
  mark {g : P ⟶ P} : g ≫ f = f → (Z ⟶ Z)
  over {g : P ⟶ P} (hg : g ≫ f = f) : mark hg ≫ i = i ≫ g
  stable {g : P ⟶ P} (hg : g ≫ f = f) (n) :
    ((Mu P _).pullR g).cycles 2 (a n).z = (a n).z

namespace Batch

variable (d : Batch ℓ i f) (F : Sh etale X)

private abbrev D (n) := (d.a n).domain (F.pull f)

private abbrev eval (n) :
    d.D F n →+ ((F.pull f).pull i).gammaObj :=
  (d.a n).evaluate (d.b n) (F.pull f)

private lemma eventual (h : Torsion F ℓ) :
    ∃ n, ∀ m ≥ n, Bijective (d.eval F m) := by
  obtain ⟨n,k⟩ := h
  exact ⟨n, fun m hm => (d.a m).evaluate_bijective (d.b m)
    ((k.pull f).dvd (pow_dvd_pow ℓ (hm.trans (Nat.le_succ _))))⟩

private abbrev up (n : ℕ) : d.D F n →+ d.D F (n+1) :=
  (d.a (n+1)).pre _ (pow_dvd_pow ℓ (Nat.le_succ _)) (F.pull f)

private lemma eval_up (n x) :
    d.eval F (n+1) (d.up F n x) = d.eval F n x := by
  unfold eval up
  rw [Ink.evaluate_pre,d.down n]

private lemma getCycle (h : Torsion F ℓ) :
    ∃ c : ((F.pull f).pull i).gammaObj →+ (F.pull f).R.cycles 2,
      ∀ n x, c (d.eval F n x) = (d.a n).stamp (F.pull f) x :=
  eventual_desc (d.eval F) (d.eventual F h)
    (fun n => (d.a n).stamp _) (fun n x =>
      ⟨_,d.eval_up F n x,(d.a _).stamp_pre _ _ (d.step n) _ x⟩)

variable {g : P ⟶ P} (hg : g ≫ f = f)

private def op (hg : g ≫ f = f) (F : Sh etale X) (n) : d.D F n →+ d.D F n :=
  ((d.a n).map (show ((F.pull f).pull g).Hom _ from F.move hg)).comp ((d.a n).pull _ (d.over hg) (F.pull f))

private lemma op_up (n x) :
    d.op hg F (n+1) (d.up F n x) = d.up F n (d.op hg F n x) := by
  rw [op, AddMonoidHom.comp_apply, up, Ink.pull_pre (k := d.a n)]
  rfl

private lemma getOp (hg : g ≫ f = f) (F : Sh etale X) (h : Torsion F ℓ) :
    ∃ o : ((F.pull f).pull i).gammaObj →+ ((F.pull f).pull i).gammaObj,
      ∀ n x, o (d.eval F n x) = d.eval F n (d.op hg F n x) := by
  refine eventual_desc (d.eval F) (d.eventual F h)
    (fun n => (d.eval F n).comp (d.op hg F n)) ?_
  intro n x
  exact ⟨_, d.eval_up F n x,
    by rw [AddMonoidHom.comp_apply, d.op_up, d.eval_up]; rfl⟩

private lemma op_natural {F G : Sh etale X} (a : F.Hom G) (n x) :
    d.op hg G n ((d.a n).map (a.pull f) x) =
      (d.a n).map (a.pull f) (d.op hg F n x) := by
  rw [op, AddMonoidHom.comp_apply, Ink.pull_map]
  exact congrArg
    (fun m => (d.a n).map m ((d.a n).pull _ (d.over hg) (F.pull f) x))
    (a.move hg)

private lemma stamp_op (n x) :
    (d.a n).stamp (F.pull f) (d.op hg F n x) =
      ((F.move hg).R.comp ((F.pull f).pullR g)).cycles 2 ((d.a n).stamp (F.pull f) x) := by
  rw [op, AddMonoidHom.comp_apply, Ink.stamp_map,
    ← Ink.stamp_pull _ _ _ (d.stable hg n)]
  rfl

/-- Application if the marked locus is geometrically point-like (finite
family), and positive exponents pass the single-level test. -/
theorem ribbon
    (exactZ : ∀ {A B C : Sh etale Z} {m : A.Hom B} {n : B.Hom C},
      Sh.Exact m n → Function.Exact m.gamma n.gamma)
    (surjZ : ∀ {A B : Sh etale Z} {m : A.Hom B}, m.Surjective → Surjective m.gamma)
    (finiteZ : ∀ {A : Sh etale Z}, (∀ p, Finite (A.pt p)) → Finite A.gammaObj)
    (onto : ∀ n (A : Sh etale X), A.Killed (ℓ^(n+1)) → (A.pull j).FinLisse →
      (d.a n).Full (A.pull f)) :
    Nonempty (Ribbon ℓ j f) := by
  choose cyc hcyc using d.getCycle
  choose op hop using fun g => d.getOp (g := g)
  refine ⟨{
    V := fun A => ((A.pull f).pull i).gammaObj
    map := AddMonoidHom.mk' (fun a => ((a.pull f).pull i).gamma) (fun _ _ => rfl)
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl
    map_exact := fun h => exactZ (fun _ => h _)
    map_surj := fun h => surjZ (fun _ => h _)
    map_inj := fun h _ _ e => Subtype.ext (funext fun p =>
      h _ (congrArg (fun t => t.val p) e))
    finite := fun h => finiteZ (fun _ => h _)
    cycle := cyc
    op := op _
    cycle_nat := ?_
    op_nat := ?_
    cycle_op := ?_
    onto := ?_
  }⟩
  · intro A B m k l x
    obtain ⟨n,h⟩ := d.eventual A k
    obtain ⟨x,rfl⟩ := (h n le_rfl).2 x
    rw [hcyc A]
    exact (hcyc B l n ((d.a n).map (m.pull f) x)).trans ((d.a n).stamp_map _ _)
  · intro g e A B m k l x
    obtain ⟨n,h⟩ := d.eventual A k
    obtain ⟨x,rfl⟩ := (h n le_rfl).2 x
    rw [hop _ _ A]
    exact (hop _ e B l n ((d.a n).map (m.pull f) x)).trans
      (congrArg (d.eval B n) (d.op_natural e m n x))
  · intro g e A k x
    obtain ⟨n,h⟩ := d.eventual A k
    obtain ⟨x,rfl⟩ := (h n le_rfl).2 x
    rw [hop,hcyc,hcyc]
    exact d.stamp_op A e n x
  · intro A k hl x
    obtain ⟨n,h⟩ := k
    obtain ⟨y,hy⟩ := onto n A (h.dvd (pow_dvd_pow ℓ (Nat.le_succ _))) hl x
    exact ⟨_,(congrArg ((A.pull f).R.π 2) (hcyc A ⟨_,h⟩ n y)).trans hy⟩

end Batch
end Ribbon
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
