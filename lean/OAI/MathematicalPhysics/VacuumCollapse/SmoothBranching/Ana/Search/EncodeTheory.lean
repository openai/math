module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.EffReal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.Search.ImEncode

/-!
# Im3 interface: effective compact families of candidates and fields

`EncodeTheory` gives:
* a `CandBox`: effectively compact search space sandwiched between weak and
  strong candidates of `Search`, with uniform effective access to values and
  jets;
* the same for jets of fields (`JetBox`) on a convex domain. In particular
  we can enlarge the search to joint candidates with auxiliary fields and
  additional closed tests involving derivatives.

This is intended for effective compactness/uniqueness proofs by
`Eff.consensus`: impose effective closed tests (semidecide their
violation, cf. `KC.subtype`), then if a candidate exists and they all
agree on readings extracted effectively, deduce computability of the
readings.

For querying the values of fields and their jets by the `effective`
tactic: `open scoped Query`. Keep queries syntactically explicit, e.g.
the term `(b.c x).g y`. This can leave side conditions (domain
membership).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.Search

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

sb_fix_matrix

open Set Real
open scoped Matrix Matrix.Norms.Elementwise ContDiff

/-- Bundled effective compact space. -/
structure SearchBox where
  X : Type
  rep : Rep X
  kc : @KC X rep

attribute [instance] SearchBox.rep SearchBox.kc

abbrev Words (n k : ℕ) := { l : List (Fin n) // l.length ≤ k }

/-- Compact search space for rays. All outputs are weak candidates,
every strong candidate is output (equality of total functions, though
access is only on the cylinder and nonnegative log clock). -/
structure CandBox (d : Data) (δ j C : ℝ) extends SearchBox where
  c : X → Cand
  weak : ∀ x, Weak d δ j C (c x)
  hit : ∀ c', Strong d δ j C c' → ∃ x, c x = c'
  eff_g_jet : Eff fun x (l : Words 4 40) (y : cyl δ) => pds l.1 (c x).g y
  eff_Γ : Eff fun x (y : cyl δ) => Coord.christApply (c x).g y
  eff_u : Eff fun x (q : Ici (0 : ℝ)) => (c x).u q
  eff_E : Eff fun x => (c x).E
  eff_L : Eff fun x => (c x).L
  eff_dir : Eff fun x => (c x).dir
  eff_value : Eff fun x (q : Ici (0 : ℝ)) => (c x).value q

variable {d : Data} {δ j C : ℝ} {n k : ℕ} {s : Set (V n)}
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [Rep F]

/-- Compact search space for fields with growth envelope `w`. -/
structure JetBox (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [Rep F]
    (k : ℕ) (s : Set (V n)) (w : ℝ → ℝ) extends SearchBox where
  f : X → V n → F
  reg : ∀ x, ContDiffOn ℝ k (f x) s
  hit : ∀ g : V n → F, ContDiffOn ℝ (k+1) g s →
    (∀ y ∈ s, jnorm (k+1) g y ≤ w ‖y‖) → ∃ x, f x = g
  eff : Eff fun x (l : Words n k) (y : s) => pds l.1 (f x) y

class EncodeTheory : Prop where
  cand {d : Data} {δ j C : ℝ} (hd : Eff d) (hδ : Eff δ) (hj : Eff j) (hC : Eff C)
      (hδp : 0 < δ) (hCl : 1 < C) :
      Nonempty (CandBox d δ j C)
  jets {n : ℕ} (k : ℕ) {s : Set (V n)}
      (ho : IsOpen s) (hc : Convex ℝ s) (hne : s.Nonempty) (he : Eff fun y => y ∈ s)
      (B : ℕ) :
      Nonempty (JetBox (V 4) k s (fun t => Real.exp (B * (1 + t))))
  pull {d : Data} {δ j C : ℝ} (a : CandBox d δ j C)
      {n m : ℕ} {s : Set (V (n+1))} {w : ℝ → ℝ}
      (b : JetBox (V 4) m s w) (ho : IsOpen s)
      (k : ℕ) (hk : k ≤ 40) (hm : k+1 ≤ m)
      {Z : Type} [Rep Z] {u : Z → a.X} {v : Z → b.X}
      (hu : Eff u) (hv : Eff v) {D : Set (V n)} (hs : MapsTo (tx 1) D s)
      (hmem : ∀ z, MapsTo (b.f (v z)) s (cyl δ)) :
      Eff fun z (l : Words n k) (y : D) =>
        pds l.1 (Coord.pullback (fun t => b.f (v z) (tx 1 t)) (a.c (u z)).g) y

/-! ### Rules for `effective` -/

namespace Query
open scoped EffTactic

@[scoped effective] lemma tx_eff : Eff (@tx n) := Eff.finCons

@[scoped effective] lemma fin_succ_eff : Eff (@Fin.succ n) :=
  Eff.pointwise fun _ => by effective

@[scoped effective] lemma sp_eff : Eff (@sp n) := by
  unfold sp
  effective

@[scoped effective] lemma rad_eff : Eff (@rad n) := by
  unfold rad
  effective

@[scoped effective] lemma bil_eff : Eff (@bil n) := by
  unfold bil
  effective

variable {Z : Type} [Rep Z]

section

variable (b : CandBox d δ j C) {x : Z → b.X} {y : Z → V 4} {q : Z → ℝ}

@[scoped effective] lemma cand_jet {l : Z → List (Fin 4)}
    (hx : Eff x) (hl : Eff l) (hy : Eff y)
    (hlen : ∀ z, (l z).length ≤ 40) (hmem : ∀ z, y z ∈ cyl δ) :
    Eff fun z => pds (l z) (b.c (x z)).g (y z) := without_expected_type
  ((b.eff_g_jet.comp hx).apps (hl.subtype_mk (h := hlen))).apps (hy.subtype_mk (h := hmem))

@[scoped effective] lemma cand_g
    (hx : Eff x) (hy : Eff y) (hmem : ∀ z, y z ∈ cyl δ) :
    Eff fun z => (b.c (x z)).g (y z) := without_expected_type
  cand_jet b (l := fun _ => []) hx (by effective) hy (fun _ => Nat.zero_le _) hmem

@[scoped effective] lemma cand_Γ
    (hx : Eff x) (hy : Eff y) (hmem : ∀ z, y z ∈ cyl δ) :
    Eff fun z => Coord.christApply (b.c (x z)).g (y z) := without_expected_type
  (b.eff_Γ.comp hx).apps (hy.subtype_mk (h := hmem))

@[scoped effective] lemma cand_E (hx : Eff x) : Eff fun z => (b.c (x z)).E :=
  without_expected_type b.eff_E.comp hx

@[scoped effective] lemma cand_L (hx : Eff x) : Eff fun z => (b.c (x z)).L :=
  without_expected_type b.eff_L.comp hx

@[scoped effective] lemma cand_dir (hx : Eff x) : Eff fun z => (b.c (x z)).dir :=
  without_expected_type b.eff_dir.comp hx

@[scoped effective] lemma cand_value (hx : Eff x) (hq : Eff q) (hmem : ∀ z, 0 ≤ q z) :
    Eff fun z => (b.c (x z)).value (q z) := without_expected_type
  (b.eff_value.comp hx).apps (hq.subtype_mk (h := hmem))

@[scoped effective] lemma cand_u (hx : Eff x) (hq : Eff q) (hmem : ∀ z, 0 ≤ q z) :
    Eff fun z => (b.c (x z)).u (q z) := without_expected_type
  (b.eff_u.comp hx).apps (hq.subtype_mk (h := hmem))

@[scoped effective] lemma cand_p (hx : Eff x) (hq : Eff q) (hmem : ∀ z, 0 ≤ q z) :
    Eff fun z => (b.c (x z)).p (q z) := by
  unfold Cand.p
  effective
  exact hmem

@[scoped effective] lemma cand_v (hx : Eff x) (hq : Eff q) (hmem : ∀ z, 0 ≤ q z) :
    Eff fun z => (b.c (x z)).v (q z) := by
  unfold Cand.v
  effective
  exact hmem

@[scoped effective] lemma cand_base (hx : Eff x) : Eff fun z => (b.c (x z)).base := by
  unfold Cand.base
  effective
  exact fun _ => le_rfl

end

variable {w : ℝ → ℝ} (b : JetBox F k s w) {x : Z → b.X} {y : Z → V n}

@[scoped effective] lemma jet {l : Z → List (Fin n)}
    (hx : Eff x) (hl : Eff l) (hy : Eff y)
    (hlen : ∀ z, (l z).length ≤ k) (hmem : ∀ z, y z ∈ s) :
    Eff fun z => pds (l z) (b.f (x z)) (y z) := without_expected_type
  ((b.eff.comp hx).apps (hl.subtype_mk (h := hlen))).apps (hy.subtype_mk (h := hmem))

@[scoped effective] lemma jet_value
    (hx : Eff x) (hy : Eff y) (hmem : ∀ z, y z ∈ s) :
    Eff fun z => b.f (x z) (y z) := without_expected_type
  jet b (l := fun _ => []) hx (by effective) hy (fun _ => Nat.zero_le _) hmem

@[scoped effective] lemma jet_pd {i : Z → Fin n}
    (hx : Eff x) (hi : Eff i) (hy : Eff y) (hk : 1 ≤ k) (hmem : ∀ z, y z ∈ s) :
    Eff fun z => pd (i z) (b.f (x z)) (y z) := without_expected_type
  jet b (l := fun z => [i z]) hx (by effective) hy (fun _ => hk) hmem

@[scoped effective] lemma jet_pd₂ {i j : Z → Fin n}
    (hx : Eff x) (hi : Eff i) (hj : Eff j) (hy : Eff y) (hk : 2 ≤ k) (hmem : ∀ z, y z ∈ s) :
    Eff fun z => pd (i z) (pd (j z) (b.f (x z))) (y z) := without_expected_type
  jet b (l := fun z => [i z, j z]) hx (by effective) hy (fun _ => hk) hmem

end Query

/-!
Example of explicit queries: testing the PDE saying the auxiliary field
parametrizes geodesics in its first argument.

```
open scoped Query in
example {s : Set (V 5)} [Overt s] {w : ℝ → ℝ}
    (a : CandBox d δ j C) (b : JetBox (V 4) 3 s w) :
    Eff fun (p : a.X × {i : b.X // MapsTo (b.f i) s (cyl δ)}) => ¬ ∀ y : s,
      let u := pd 0 (b.f p.2) y
      pd 0 (pd 0 (b.f p.2)) y +
        Coord.christApply (a.c p.1).g (b.f p.2 y) u u = 0 := by
  effective
  · decide
  · exact fun z => z.2.2
  · exact fun z => z.1.2.2 z.2.2
  · decide
```
-/

/-! ### Basic consensus conclusion -/

theorem makeImEncode [EncodeTheory] : ImEncode where
  run hd hδ hj hC hδp hCl hex _ _ _ _ h := by
    obtain ⟨b⟩ := EncodeTheory.cand hd hδ hj hC hδp hCl
    have : Nonempty b.X := by
      obtain ⟨c, hc⟩ := hex
      obtain ⟨x, _⟩ := b.hit c hc
      exact ⟨x⟩
    have hc (x) := h _ (b.weak x)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Eff.consensus (X := b.X)
    · exact b.eff_L.congr fun x => (hc x).1
    · exact (Query.cand_base b Eff.id).congr fun x => (hc x).2.1
    · exact b.eff_dir.congr fun x => (hc x).2.2.1
    · exact b.eff_value.congr fun x => funext fun q => (hc x).2.2.2 q.1 q.2

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Ana.Search.makeImEncode

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.Search
