module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Island
import OAI.NumberTheory.Langlands.Cyc.Near
import OAI.NumberTheory.Langlands.Cyc.Branches

/-!
Repacking a guest near a desired tag as z varies in compact sets.

**Limit** tags will be standard, but actual tags along such a trap need not
be standard. This distinction avoids selection of a continuous exact
standard form.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.ArcRY

open Filter LatticeModifications Cyc
open scoped _root_.Topology

/-- Diagonalize selections of improving precision near x. -/
private lemma choose_best {X Y : Type} [MetricSpace X] (o : X)
    (P : X → Y → Prop) (Q : ℕ → Y → Prop) (down : Antitone Q)
    (at_o : ∃ y, P o y ∧ ∀ n, Q n y)
    (h : ∀ n, ∀ᶠ x in 𝓝 o, ∃ y, P x y ∧ Q n y)
    (base : ∀ x, ∃ y, P x y) :
    ∃ f : X → Y, (∀ x, P x (f x)) ∧ ∀ n, ∀ᶠ x in 𝓝 o, Q n (f x) := by
  let A x : Set ℕ := {n | (n : ℝ) * dist x o < 1 ∧ ∃ y, P x y ∧ Q n y}
  have pick x : ∃ y, P x y ∧ ∀ n ∈ A x, Q n y := by
    rcases eq_or_ne x o with rfl|hne
    · obtain ⟨y,hy,good⟩ := at_o
      exact ⟨y,hy,fun n _ => good n⟩
    by_cases ha : (A x).Nonempty
    · obtain ⟨N,hN⟩ := exists_nat_gt (1 / dist x o)
      have hb : BddAbove (A x) := by
        refine ⟨N, fun n hn => Nat.cast_le (α := ℝ) |>.mp ?_⟩
        exact (((lt_div_iff₀ (dist_pos.mpr hne)).mpr hn.1).trans hN).le
      obtain ⟨_,y,hy,good⟩ := Nat.sSup_mem ha hb
      exact ⟨y,hy,fun _ hn => down (le_csSup hb hn) y good⟩
    · exact (base x).imp fun _ hy => ⟨hy,fun n hn => (ha ⟨n,hn⟩).elim⟩
  choose f pf qf using pick
  refine ⟨f,pf,fun n => ?_⟩
  have hc : Continuous (fun x => (n : ℝ) * dist x o) := by fun_prop
  filter_upwards [h n, (hc.tendsto o).eventually (gt_mem_nhds
    (show (n:ℝ)*dist o o < 1 by simp))] with x hx g
  exact qf x n ⟨g,hx⟩

variable {p : Nat.Primes}

/-- Associate representatives for a motif near a point, converging
in the tag topology to a given associated tag at that point. -/
lemma retag (m : Motif p) (o : Pt p) (t : StringTag p)
    (has : Associated (m.tag o.val).α t.α) :
    ∃ f : Pt p → StringTag p, (∀ x, Associated (m.tag x.val).α (f x).α) ∧
      ∀ d, ∀ᶠ x in 𝓝 o, (f x).α - t.α ∈ ideal p d := by
  let P (x : Pt p) (y : StringTag p) := Associated (m.tag x.val).α y.α
  let Q (n : ℕ) (y : StringTag p) := y.α - t.α ∈ ideal p n
  suffices h : ∀ n, ∀ᶠ x in 𝓝 o, ∃ y, P x y ∧ Q n y by
    obtain ⟨f,hf,lim⟩ := choose_best o P Q
      (fun _ _ le _ h => ideal_anti (Nat.cast_le.mpr le) h)
      ⟨t, has, by simp [Q]⟩ h
      (fun x => ⟨m.tag x.val, Associated.refl _⟩)
    refine ⟨f,hf,fun d => ?_⟩
    obtain ⟨n,hn⟩ := exists_nat_gt d
    exact (lim n).mono fun _ h => ideal_anti hn.le h
  intro n
  obtain ⟨c,hc,s⟩ := m.supports_pos
  obtain ⟨u,hu⟩ := has
  obtain ⟨a,ha,e⟩ := t.deep
  let q : ℝ := max (n : ℝ) a / c
  have pos : 0 < q := div_pos (ha.trans_le (le_max_right ..)) hc
  have enough : c * q = max (n : ℝ) a := mul_div_cancel₀ _ hc.ne'
  filter_upwards [(continuous_subtype_val.tendsto o).eventually (o.prop.disk.eventually_contact q)]
    with x hx
  obtain ⟨w,h⟩ := Motif.contact o.prop.disk x.prop.disk hx.symm pos.le s
  let b := (m.tag x.val).α * (w*u).val
  have g : b - t.α ∈ ideal p (max (n : ℝ) a) := by
    rw [← enough, ← hu]
    rw [show b = w.val * (m.tag x.val).α * u.val from by simp [b]; ring, ← sub_mul]
    exact Ideal.mul_mem_right _ _ ((sub_mem_comm_iff ..).mp h)
  have l : b - p.val ∈ ideal p a := by
    rw [← sub_add_sub_cancel b t.α]
    exact add_mem (ideal_anti (le_max_right ..) g) e
  exact ⟨⟨b,a,ha,l⟩,⟨w*u,rfl⟩,ideal_anti (le_max_left ..) g⟩

variable {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {I : Type} {U : UFrame I}

lemma rack_limit {v : I → Vesper l y} {z : Vesper.Ends v}
    (r : Vesper.Racked U v z) (v₀ : Vesper l y)
    (e : ∀ᶠ i in U.f, v i = v₀) :
    ∃ o : v₀.a.End, Tendsto (fun i => (z i).val) U.f (𝓝 o.val) := by
  obtain ⟨R,h⟩ := r
  have g : ∀ᶠ i in U.f, (z i).val ∈ R.set v₀.a v₀.b :=
    (h.and e).mono fun i k => k.2 ▸ k.1
  obtain ⟨o,ho,t⟩ := (R.compact _ _).ultrafilter_le_nhds' (U.ultra.map (fun i => (z i).val)) g
  exact ⟨⟨o,R.lies _ _ _ ho⟩,t⟩

private lemma retag_fixed (m : Motif p) (o : Pt p) (t : StringTag p)
    (has : Associated (m.tag o.val).α t.α) :
    ∃ f : Pt p → StringTag p, (∀ x, Associated (m.tag x.val).α (f x).α) ∧
      (∀ d, ∀ᶠ x in 𝓝 o, (f x).α - t.α ∈ ideal p d) ∧
      (∀ b, m = .fixed b → ∀ x, f x = t) := by
  cases m with
  | inl b =>
    exact ⟨fun _ => t, fun _ => has, by simp, by simp⟩
  | inr k =>
    obtain ⟨f,a,h⟩ := retag (.moving k) o t has
    exact ⟨f,a,h,by intro _ e; cases e⟩

open Supply

def SameTags (v : Vesper l y) (w₀ w : Venue l y) : Prop :=
  ∀ s j b, v.motif s j = .fixed b → w.tag s j = w₀.tag s j

lemma repack {v : I → Vesper l y} {z : Vesper.Ends v}
    {v₀ : Vesper l y}
    (e : ∀ᶠ i in U.f, v i = v₀)
    {o : Pt p} (hz : Tendsto (fun i => (z i).val) U.f (𝓝 o))
    {f : Face} {w₀ : Venue l y}
    (guest : v₀.Guest o f.slots w₀)
    (legal : Terrain.Legal f (v₀.atVenue w₀)) :
    ∃ w, Vesper.Welcomes U f v z w (v₀.atVenue w₀) ∧ ∀ i, SameTags v₀ w₀ (w i) := by
  classical
  have h (s : ℕ) j :
      ∃ r : Pt p → StringTag p,
        (s ∈ f.slots → ∀ x, Associated ((v₀.motif s j).tag x.val).α (r x).α) ∧
        (∀ d, ∀ᶠ x in 𝓝 o, (r x).α - (w₀.tag s j).α ∈ ideal p d) ∧
        (∀ b, v₀.motif s j = .fixed b → ∀ x, r x = w₀.tag s j) := by
    by_cases hs : s ∈ f.slots
    · obtain ⟨r,a,b⟩ := retag_fixed _ o (w₀.tag s j) (guest s hs j)
      exact ⟨r, fun _ => a, b⟩
    · exact ⟨fun _ => w₀.tag s j, (hs · |>.elim), by simp⟩
  choose r a b c using h
  let w i : Venue l y := ⟨fun s j => r s j (z i).val⟩
  refine ⟨w, ⟨?_,?_⟩, fun _ s j _ he => c s j _ he _⟩
  · refine e.mono fun i hi s hs j => ?_
    change Associated (((v i).motif s j).tag (z i).val.val).α _
    simpa only [hi] using a s j hs (z i).val
  · exact {
      toLegal := legal
      venue := fun s _ j d => hz.eventually (b s j d)
      side := fun s _ => e.mono fun _ hi => congrArg (fun u => u.base.side s) hi
      colors := fun s _ => tendsto_const_nhds.congr' (e.mono fun _ hi =>
        congrArg (fun u => u.base.colors s) hi.symm)
    }

end OAI.NumberTheory.Langlands.ArithmeticShtukas.ArcRY

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Vesper

open LatticeModifications Cyc

variable {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}

private lemma rot_motif (m : Motif p) (z : Pt p) (g : (chart p).Spin) :
    Associated (m.tag z.val).α (m.tag (((chart p).rot g z : Pt p).val)).α := by
  cases m with
  | inl t => exact Associated.refl _
  | inr k =>
    let z' : Pt p := (chart p).rot g z
    have a : Associated (tag p z.val).α (tag p z'.val).α := by
      rw [tag_α p z.prop.disk, tag_α p z'.prop.disk]
      exact B_pow_assoc z.prop.disk g
    exact a.map (Witt.frob ^ k)

lemma Guest.rot {v : Vesper l y} {z : Pt p} {Z} {w : Venue l y} (h : v.Guest z Z w)
    (g : (chart p).Spin) : v.Guest ((chart p).rot g z) Z w :=
  fun _ i j => (rot_motif _ _ _).symm.trans (h _ i j)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Vesper
