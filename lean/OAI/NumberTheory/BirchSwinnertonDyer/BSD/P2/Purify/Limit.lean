module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Sum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.UltraComplete
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Transport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Transport.Rep.Biproduct
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.UL

/-! Ultralimits of models. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify

open _root_.CategoryTheory CategoryTheory Limits SharedCat Transport Filter Topology
open PCut

/-! ## Transport of PP operations -/

section

variable {ι : Type*} {C : ι → Type*} [∀ i, Category* (C i)] [∀ i, Abelian (C i)]
variable {D : Type*} [Category* D] [Abelian D] {R : Transport C D}
variable {X Y} (x : R.Rep X Y)

def powerRep (I : Type) [Finite I] :
    R.Rep (fun i => Power (X i) I) (Power Y I) :=
  Rep.biproduct (fun _ => x)


variable {I J : Type} [Finite I] [Finite J]

lemma power_π (i : I) :
    (powerRep x I).Hom x (fun n => Power.π (X n) i) (Power.π Y i) :=
  Rep.π (fun _ => x) i

lemma power_select (f : I → J) :
    (powerRep x J).Hom (powerRep x I)
      (fun n => Power.select (X n) f) (Power.select Y f) :=
  Rep.lift (fun i => power_π x (f i))

lemma power_add (i j k : I) :
    (powerRep x I).Sub (fun n => PCut.add (X n) i j k) (PCut.add Y i j k) :=
  (((power_π x i).add (power_π x j)).sub (power_π x k)).kernel

variable {x}

lemma power_label (i : I) {s t} (hs : x.Sub s t) :
    (powerRep x I).Sub (fun n => label i (s n)) (label i t) :=
  hs.pull (power_π x i)

lemma power_pull (f : I → J) {s t} (hs : (powerRep x I).Sub s t) :
    (powerRep x J).Sub (fun n => pullVar f (s n)) (pullVar f t) :=
  hs.pull (power_select x f)

lemma power_push (f : I → J) {s t} (hs : (powerRep x J).Sub s t) :
    (powerRep x I).Sub (fun n => pushVar f (s n)) (pushVar f t) :=
  hs.push (power_select x f)

lemma power_copies (I : Type) [Finite I] {s t} (hs : x.Sub s t) :
    (powerRep x I).Sub (fun n => copies I (s n)) (copies I t) := by
  let := Fintype.ofFinite I
  simp_rw [copies_eq_inf_label]
  exact Rep.Sub.finset_inf _ (fun i _ => power_label i hs)

lemma power_eval {L : Type*} {s : ∀ n, L → Subobject (X n)} {t : L → Subobject Y}
    (hs : ∀ l, x.Sub (fun n => s n l) (t l)) (a : Fml L I) :
    (powerRep x I).Sub (fun n => a.eval (s n)) (a.eval t) := by
  induction a with
  | top => rw [Fml.eval]; exact Rep.top _
  | add => exact power_add ..
  | label i l => exact power_label i (hs l)
  | inf _ _ h g => exact h.inf g
  | sup _ _ h g => exact h.sup g
  | pull f _ h => exact power_pull f h
  | push f _ h => exact power_push f h

end


universe v

variable {P : Blueprint.{0}} {ι : Type 1}

structure Approx (u : Ultrafilter ι) (m : ι → Pack.{v} P ℕ)
    (w : ι → ℝ) (t : ℝ) : Prop where
  nonneg (i) : 0 ≤ w i
  mass (i) : w i * len (m i).X = t
  flags (i) : (m i).M.HasFlags
  lengths (l) : ∀ᶠ i in u, size ((m i).M l) = len (m i).X * P.fraction l
  square {D : Type} [Finite D] (f : D ↪ ℕ) {l g a b : P.Label D} : P.sq l g a b →
    ∀ᶠ i in u, Square ((m i).M (l.rename f)) ((m i).M (g.rename f))
      ((m i).M (a.rename f)) ((m i).M (b.rename f))
  spectator (l : P.Label ℕ) {I : Type} [Finite I] (a : Fml (P.Label ℕ) I) :
    Disjoint l.axes a.axes →
      ∀ᶠ i in u, size (copies I ((m i).M l) ⊓ a.eval (m i).M) =
        size (a.eval (m i).M) * P.fraction l
  free (i) : P.rational → Free (m i).X
  exchange {I : Type} [Finite I] (a : Fml (P.Label ℕ) I) (σ : Equiv.Perm ℕ) :
    ∀ᶠ i in u, size (a.eval ((m i).M.rename σ)) = size (a.eval (m i).M)

variable {u : Ultrafilter ι} {m : ι → Pack.{v} P ℕ} {w : ι → ℝ} {t : ℝ}


namespace Approx

lemma of_valid (hw : ∀ i, 0 ≤ w i) (ht : ∀ i, w i * len (m i).X = t)
    (v : ∀ i, (m i).M.Valid) (e : ∀ i, (m i).M.Exchange) :
    Approx u m w t where
  nonneg := hw
  mass := ht
  flags i := (v i).hasFlags
  lengths l := .of_forall (fun i => (v i).lengths l)
  square f _ _ _ _ sq := .of_forall (fun i => (v i).square f sq)
  spectator l _ _ a d := .of_forall (fun i => (v i).spectator l a d)
  free i := (v i).free
  exchange a σ := .of_forall (fun i => e i a σ)


variable (h : Approx u m w t)

def U : Ultra (fun i => (m i).C) :=
  let _ := h
  Ultra.scaled _ u w

lemma weight : h.U.ScaledBy w := Ultra.scaled_scaledBy (.of_forall h.nonneg)

def X : h.U.UL := ⟨fun i => (m i).X, Ultra.scaled_bounded (.of_forall fun i => (h.mass i).le)⟩

def x : h.U.Rep (fun i => (m i).X) h.X := h.U.refl h.X

lemma mass_lim : len h.X = t :=
  tendsto_nhds_unique_of_eventuallyEq (h.x.weighted_tendsto_len h.weight)
    tendsto_const_nhds (.of_forall h.mass)


instance [CountablyIncomplete u] : CountablyIncomplete h.U.u :=
  ‹CountablyIncomplete u›

def M : Model P ℕ h.X :=
  ⟨fun l => h.U.cut h.X (fun i => (m i).M l)⟩

lemma label (l) : h.x.Sub (fun i => (m i).M l) (h.M l) := h.U.sub_cut h.X (fun i => (m i).M l)


variable {I : Type} [Finite I]

lemma eval (a : Fml (P.Label ℕ) I) :
    (powerRep h.x I).Sub (fun i => a.eval (m i).M) (a.eval h.M) :=
  power_eval h.label a

lemma eval_lim (a : Fml (P.Label ℕ) I) :
    Tendsto (fun i => w i * size (a.eval (m i).M)) u (𝓝 (size (a.eval h.M))) :=
  (h.eval a).weighted_tendsto_size h.weight


lemma valid : h.M.Valid where
  lengths l := tendsto_nhds_unique_of_eventuallyEq
    ((h.label l).weighted_tendsto_size h.weight)
    ((h.x.weighted_tendsto_len h.weight).mul_const _)
    ((h.lengths l).mono fun _ hi => by simp only [hi, mul_assoc])
  anti j g _ _ le := (h.label _).le (h.label _) fun i => (h.flags i j).anti g le
  square f _ _ _ _ sq :=
    ⟨((h.label _).inf (h.label _)).eq_eventually (h.label _) ((h.square f sq).mono fun _ => And.left),
    ((h.label _).sup (h.label _)).eq_eventually (h.label _) ((h.square f sq).mono fun _ => And.right)⟩
  spectator l _ _ a d := tendsto_nhds_unique_of_eventuallyEq
    (((power_copies _ (h.label l)).inf (h.eval a)).weighted_tendsto_size h.weight)
    ((h.eval_lim a).mul_const _)
    ((h.spectator l a d).mono fun _ hi => by simp only [hi, mul_assoc])
  free r n nz := (h.x.id.nsmul n).mono_eventually (.of_forall fun i => h.free i r n nz)


lemma exch : h.M.Exchange := by
  intro J _ a σ
  rw [Model.eval_rename]
  refine tendsto_nhds_unique_of_eventuallyEq (h.eval_lim _) (h.eval_lim _) ?_
  filter_upwards [h.exchange a σ] with i hi
  rw [← Model.eval_rename, hi]

open Score

def scalar {α : Type*} (g : α → ℝ) : Term α → ℝ
  | .atom i => g i
  | .const c => c
  | .shift e c => scalar g e + c
  | .scale e c => max 0 c * scalar g e
  | .inf e f => min (scalar g e) (scalar g f)
  | .add e f => scalar g e + scalar g f

lemma eval_scalar {α L : Type*} [CompleteLattice L] [HasGap L] (g : α → ℝ) (e : Term α) :
    e.eval (fun i => Score.const (g i)) = (Score.const (scalar g e) : Score L) := by
  induction e <;> simp only [Term.eval, scalar, *, shift_const, const_add_const]
  case scale _ c _ =>
    rcases le_total 0 c with h|h
    · rw [max_eq_right h, scale_const h]
    · rw [max_eq_left h, scale, _root_.dite_eq_right h.not_gt, zero_mul]; rfl
  case inf => exact (Monotone.map_inf const_mono _ _).symm

variable [CountablyIncomplete u]

def φ : BoundedLatticeHom (∀ i, Subobject (m i).X) (Subobject h.X) :=
  h.U.cutHom h.X

lemma level (k a) :
    h.φ (fun i => ((m i).M.flags k).level a) = (h.M.flags k).level a := by
  simp only [(h.flags _).level, h.valid.hasFlags.level]; rfl

lemma tracks (k) : Tracks h.φ (fun i => (m i).M.flags k) (h.M.flags k) := by
  apply Tracks.of_level
  intro a
  simp_rw [h.level]
  exact (h.M.flags k).left a


lemma trace_lim (e : Term (ℕ × P.F)) :
    Tendsto (fun i => w i * (e.eval (m i).M.flags).trace) u
      (𝓝 (e.eval h.M.flags).trace) := by
  have tr := Tracks.eval h.tracks e
  let z (i) : (ι → ℝ) →ₗ[ℝ] ℝ := w i • LinearMap.proj i
  refine tr.tendsto_linear_trace z (.of_forall fun i _ _ le =>
    mul_le_mul_of_nonneg_left (le i) (h.nonneg i))
    (fun x => h.weight.tendsto_size h.X x)
    (a := scalar (fun k => P.lo k.2) e) (b := scalar (fun k => P.hi k.2) e) ?_
  intro i
  rw [← eval_scalar, ← eval_scalar]
  exact ⟨e.eval_mono (h.flags i).lo_le, e.eval_mono (h.flags i).le_hi⟩


lemma balanced (hb : ∀ i, EntropyLaw (m i).M.flags) : h.M.Balanced := by
  refine ⟨⟨h.valid, ?_⟩, h.exch⟩
  exact EntropyLaw.limit_scaled (φ:=h.φ) w h.nonneg (fun z => h.weight.tendsto_size h.X z)
    h.tracks (.of_forall hb)

def pack : Pack.{max v 1} P ℕ := ⟨_,_,h.M⟩


end Approx

/-! ### Seed and optimizer -/

abbrev SeqIdx := ULift.{1} ℕ

def tail : Ultrafilter SeqIdx := (Ultrafilter.of (atTop : Filter ℕ)).map ULift.up

lemma tail_lim : Tendsto (fun i : SeqIdx => i.down) tail atTop := by
  rw [Tendsto, tail, Ultrafilter.coe_map, map_map]
  change map id _ ≤ _
  rw [Filter.map_id]
  exact Ultrafilter.of_le _

instance : CountablyIncomplete tail := ⟨_, tail_lim⟩


private def fold (i : SeqIdx) (x : ℕ) : Fin (i.down+3) :=
  ⟨_, Nat.mod_lt x (by omega)⟩

private lemma fold_inj {s : Set ℕ} (hs : s.Finite) :
    ∀ᶠ i in tail, s.InjOn (fold i) := by
  obtain ⟨b,hb⟩ := hs.bddAbove
  filter_upwards [tail_lim.eventually (eventually_ge_atTop b)] with i hi
  intro x hx y hy e
  have small {x} (hx : x ∈ s) : x < i.down + 3 :=
    lt_of_le_of_lt ((hb hx).trans hi) (by omega)
  simpa only [fold, Nat.mod_eq_of_lt (small hx), Nat.mod_eq_of_lt (small hy)] using
    congrArg Fin.val e

lemma Model.rename_comp {C : Type*} [Category* C] {A B D : Type} {X : C}
    (M : Model P D X) (g : B → D) (f : A → B) :
    ((M.rename g).rename f).val = (M.rename (g ∘ f)).val :=
  funext fun _ => congrArg M.val (Lab.rename_rename ..)

lemma seed (fin : FiniteModels P) :
    ∃ q : Pack.{1} P ℕ, q.M.Balanced ∧ len q.X = 1 := by
  choose p hp pos using fun i : SeqIdx => balanced_finite fin (i.down+3) (by omega)
  let m (i) : Pack.{0} P ℕ := ⟨_,_, (p i).M.rename (fold i)⟩
  have h : Approx tail m (fun i => (len (p i).X)⁻¹) 1 := {
    nonneg i := inv_nonneg.mpr (pos i).le
    mass i := inv_mul_cancel₀ (pos i).ne'
    flags i := (hp i).hasFlags.rename _
    lengths l := (fold_inj l.axes_finite).mono fun i => (hp i).lengths_rename _ _
    square f _ _ _ _ sq := by
      filter_upwards [fold_inj (Set.finite_range f)] with i hi
      exact (hp i).square_rename (fold i) f
        (fun x y h => f.injective (hi ⟨x,rfl⟩ ⟨y,rfl⟩ h)) sq
    spectator l _ _ a d := (fold_inj (l.axes_finite.union a.axes_finite)).mono
      fun i => (hp i).spectator_rename _ _ _ d
    free i := (hp i).free
    exchange a σ := by
      filter_upwards [fold_inj a.axes_finite, fold_inj (a.axes_finite.image σ)] with i h g
      dsimp only [m]
      rw [Model.rename_comp]
      exact Model.Exchange.size_rename (hp i).exchange a _ _
        (g.comp σ.injective.injOn (Set.mapsTo_image ..)) h
  }
  exact ⟨h.pack, h.balanced (fun i => (hp i).entropy_rename _), h.mass_lim⟩


lemma normalized_limit (u : Ultrafilter ι) [CountablyIncomplete u]
    (x : ι → Test P → ℝ) (hx : ∀ i, x i ∈ tables P) :
    ∃ (m : Pack.{1} P ℕ) (y : Test P → ℝ),
      m.M.Balanced ∧ len m.X = 1 ∧ Represents m.M y ∧ Tendsto x u (𝓝 y) := by
  choose m b pos r using hx
  have h : Approx u m (fun i => (len (m i).X)⁻¹) 1 :=
    .of_valid (fun i => inv_nonneg.mpr (pos i).le)
      (fun i => inv_mul_cancel₀ (pos i).ne')
      (fun i => (b i).toValid) (fun i => (b i).exchange)

  refine ⟨h.pack, (fun j => size (j.a.eval h.M)),
    h.balanced (fun i => (b i).entropy), h.mass_lim,
    (show Represents h.M _ from fun j => by simp only [h.mass_lim, one_mul]), tendsto_pi_nhds.mpr ?_⟩
  intro j
  refine (h.eval_lim j.a).congr fun i => ?_
  rw [r i j, inv_mul_cancel_left₀ (pos i).ne']


lemma compact_tables : IsCompact (tables P) := by
  rw [isCompact_iff_compactSpace]
  constructor
  rw [isCompact_iff_ultrafilter_le_nhds]
  intro v _
  let u := v.bind fun a => tail.map (Prod.mk a)
  have both (s) : s ∈ u ↔ ∀ᶠ a in v, ∀ᶠ b in tail, (a,b) ∈ s := Iff.rfl
  have : CountablyIncomplete u := ⟨fun p => p.2.down,
    fun _ h => (both _).mpr (.of_forall fun _ => tail_lim h)⟩
  obtain ⟨m,y,b,one,r,t⟩ := normalized_limit u (fun p => p.1.val) (fun p => p.1.property)
  refine ⟨⟨y,m,b, by rw [one]; exact zero_lt_one,r⟩, trivial, ?_⟩
  have uv : u.map Prod.fst = v := Ultrafilter.coe_le_coe.mp (by
    intro s h
    exact (both _).mpr (mem_of_superset h fun _ hx => .of_forall fun _ => hx))
  rw [← uv, Ultrafilter.coe_map]
  exact tendsto_subtype_rng.mpr t


theorem master (h : (tables P).Nonempty) : Nonempty (Master P) := by
  obtain ⟨x, hx, tx⟩ := exists_lexMax Test.Kernel compact_tables h
  obtain ⟨m,y,b,one,r,t⟩ := normalized_limit tail (fun _ => x) (fun _ => hx)
  have : x = y := tendsto_nhds_unique tendsto_const_nhds t
  subst y
  exact ⟨⟨m,b,one,x,r,hx,tx⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify
