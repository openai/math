module
public import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Win.Trial
public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.RankConeExist
public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.RankConeAPI
public import OAI.NumberTheory.BSD.RADCOM.C09.Relax.ValCone

/-!
# Building a limiting carpet

Given a sequence of trials at tolerances tending to zero, we
take a metric ultraproduct, with relaxed degree. The wiring
operations are Lipschitz, so well-defined on the limit cuts.
This file constructs the limiting carpet; the trial and
ballot conditions are handled separately.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Carpet.Win

open OAI.NumberTheory.HeckeWeil.AR Filter Topology

variable {S : Studio} {P : Carpet S} {σ : Setup P}

structure Sequence (σ : Setup P) where
  I : Type 1
  U : Ultrafilter I
  [free : FreeUl U]
  b : I → Ballot σ
  zero : Tendsto (fun i => (b i).tol) U (𝓝 0)

attribute [instance] Sequence.free

variable (s : Sequence σ)

abbrev Sequence.q (i) := (s.b i).Q
abbrev Sequence.Cuts (A) := ∀ i, (s.q i).Cut A

structure Cone extends CarpetData S where
  c (A) : RankCone s.U (fun i => (s.q i).Cut A) (Cut A)
  onto (A) : Function.Surjective (c A).lim

theorem Sequence.cone : Nonempty (Cone s) := by
  choose M inst c onto using fun A =>
    RankCone.exists_surjective' (U := s.U) (L := fun i => (s.q i).Cut A)
      ⟨P.rk A, .of_forall fun i => ((s.b i).rk A).le⟩
  exact ⟨⟨@CarpetData.mk _ M inst, c, onto⟩⟩

namespace Cone

variable {s} (L : Cone s) {A B C : S.Obj}

def R (xs : s.Cuts A) (x : L.Cut A) : Prop := (L.c A).Rep xs x

lemma valCone (A) : ValCone s.U ⊤ ⊤ (L.R (A := A)) := (L.c A).valCone

def lim (xs : s.Cuts A) := (L.c A).lim xs

def rep (x : L.Cut A) := (L.onto A x).choose

lemma r_lim (xs : s.Cuts A) : L.R xs (L.lim xs) := rfl

lemma r (x : L.Cut A) : L.R (L.rep x) x := (L.onto A x).choose_spec

lemma bot (A) : L.R (fun _ => ⊥) (⊥ : L.Cut A) := (L.valCone A).bot
lemma top (A) : L.R (fun _ => ⊤) (⊤ : L.Cut A) := (L.valCone A).top

namespace R
variable {L} {xs ys : s.Cuts A} {x y : L.Cut A}

lemma length (hx : L.R xs x) :
    Tendsto (fun i => len (xs i)) s.U (𝓝 (len x)) := by
  cases hx; exact (L.c A).tendsto_len' xs

lemma sup (hx : L.R xs x) (hy : L.R ys y) :
    L.R (fun i => xs i ⊔ ys i) (x ⊔ y) :=
  (L.valCone A).sup hx hy

lemma inf (hx : L.R xs x) (hy : L.R ys y) :
    L.R (fun i => xs i ⊓ ys i) (x ⊓ y) :=
  (L.valCone A).inf hx hy

lemma eq (hx : L.R xs x) (hy : L.R ys y) (h : ∀ i, xs i = ys i) : x = y :=
  (L.valCone A).eq hx hy (.of_forall h)

lemma le (hx : L.R xs x) (hy : L.R ys y) (h : ∀ i, xs i ≤ ys i) : x ≤ y :=
  (L.valCone A).le hx hy (.of_forall h)

lemma distance (hx : L.R xs x) (hy : L.R ys y) :
    Tendsto (fun i => dist (xs i) (ys i)) s.U (𝓝 (dist x y)) := by
  cases hx; cases hy; exact (L.c A).tendsto_dist' xs ys

end R

lemma rk (A) : len (⊤ : L.Cut A) = P.rk A :=
  tendsto_nhds_unique (L.top A).length
    (tendsto_const_nhds.congr (fun i => ((s.b i).rk A).symm))

section Degree

def D (A) : Deg (L.Cut A) ℝ :=
  Deg.relax s.U L.R (fun i => (s.q i).D A)

lemma relax (A) :
    Deg.Relax s.U L.R (fun i => (s.q i).D A) (L.D A) := by
  refine Deg.RelaxBdd.relax ?_ (L.valCone A) dist_eq_d1
  obtain ⟨c, hc, hb⟩ := σ.uniform A
  refine ⟨c * P.rk A, .of_forall fun i x hx => ?_⟩
  rw [← (s.b i).rk]
  exact ((hb (s.b i).toTrial).upper hx).trans
    (mul_le_mul_of_nonneg_left ((s.q i).len_le_rk x) hc)

lemma bounds {cs : s.I → ℝ} {c} (hc : Tendsto cs s.U (𝓝 c))
    (hb : ∀ i, (s.q i).Band A (cs i))
    {x : L.Cut A} (hx : (L.D A).Reg x) :
    (L.D A).deg x ≤ c * len x ∧
      (L.D A).deg x ≤ P.total A + c * (len (⊤ : L.Cut A) - len x) := by
  obtain ⟨xs, h⟩ := (L.relax A).upper hx
  constructor
  · exact le_of_tendsto_of_tendsto h.lim (hc.mul h.rep.length)
      (h.ev.mono fun i hi => (hb i).upper hi)
  · have total : Tendsto (fun i => (s.q i).total A) s.U (𝓝 (P.total A)) :=
      tendsto_const_nhds.congr (fun i => ((s.b i).total A).symm)
    exact le_of_tendsto_of_tendsto h.lim
      (total.add (hc.mul ((L.top A).length.sub h.rep.length)))
      (h.ev.mono fun i hi => (hb i).lower hi)

lemma ev_law (s : Sequence σ) (A) : ∀ᶠ i in s.U, ((s.q i).D A).Law :=
  .of_forall fun i => ((s.q i).full A).toLaw

lemma full_total (A) : (L.D A).Full ∧ (L.D A).deg ⊤ = P.total A := by
  obtain ⟨c, _, hb⟩ := σ.uniform A
  have bounds := @bounds _ _ _ _ L A _ c tendsto_const_nhds (fun i => hb (s.b i).toTrial)
  have z : Tendsto (fun i => ((s.q i).D A).deg ⊥) s.U (𝓝 0) :=
    tendsto_const_nhds.congr (fun i => ((s.q i).deg_bot A).symm)
  have t : Tendsto (fun i => (s.q i).total A) s.U (𝓝 (P.total A)) :=
    tendsto_const_nhds.congr (fun i => ((s.b i).total A).symm)
  obtain ⟨hz, zz⟩ := (L.relax A).lower (L.bot A) (.of_forall fun i => (s.q i).reg_bot A) z
  obtain ⟨ht, tt⟩ := (L.relax A).lower (L.top A) (.of_forall fun i => (s.q i).reg_top A) t
  have : (L.D A).deg ⊥ = 0 :=
    le_antisymm (by simpa [len_bot_eq] using (bounds hz).1) zz
  rw [← this] at z
  have good := (L.relax A).good (L.valCone A) dist_eq_d1 (ev_law s A)
    ⟨L.bot A, hz, .of_forall fun i => (s.q i).reg_bot A, z⟩
  exact ⟨⟨good, ht, fun _ => le_top⟩, le_antisymm (by simpa using (bounds ht).2) tt⟩

end Degree

section Operations

def apply (f : ∀ i, (s.q i).Cut A → (s.q i).Cut B) (x : L.Cut A) :=
  L.lim (fun i => f i (L.rep x i))

variable {L}

lemma R.apply {xs x} (hx : L.R xs x) (f : ∀ i, (s.q i).Cut A → (s.q i).Cut B)
    (k : ℝ) (lip : ∀ i u v, dist (f i u) (f i v) ≤ dist u v * k) :
    L.R (fun i => f i (xs i)) (L.apply f x) := by
  refine ((L.c B).eq_iff_dist' ..).mpr ?_
  have hz := (hx.distance (L.r x)).mul_const k
  rw [dist_self, zero_mul] at hz
  exact squeeze_zero (fun _ => dist_nonneg) (fun i => lip i _ _) hz

variable (L)

def map (f : S.Hom A B) := L.apply (fun i => (s.q i).map f)
def comap (f : S.Hom A B) := L.apply (fun i => (s.q i).comap f)
def right (x : L.Cut A) (B) := L.apply (fun i u => (s.q i).right u B) x

namespace R
variable {L}

lemma mp {xs x} (hx : L.R xs x) (f : S.Hom A B) :
    L.R (fun i => (s.q i).map f (xs i)) (L.map f x) :=
  hx.apply _ 1 fun i u v => by rw [mul_one]; exact (s.q i).dist_map_le f u v

lemma co {ys y} (hy : L.R ys y) (f : S.Hom A B) :
    L.R (fun i => (s.q i).comap f (ys i)) (L.comap f y) :=
  hy.apply _ 1 fun i u v => by rw [mul_one]; exact (s.q i).dist_comap_le f u v

lemma rt {xs} {x : L.Cut A} (hx : L.R xs x) (B) :
    L.R (fun i => (s.q i).right (xs i) B) (L.right x B) :=
  hx.apply _ (P.rk B) fun i u v => by rw [(s.q i).dist_right, ← (s.b i).rk]

end R

lemma gap_map (f : S.Hom A B) (x : L.Cut A) (y : L.Cut B) :
    gap x (L.comap f y) = gap (L.map f x) y :=
  tendsto_nhds_unique_of_eventuallyEq
    ((L.r x).length.sub ((L.r x).inf ((L.r y).co f)).length)
    (((L.r x).mp f).length.sub (((L.r x).mp f).inf (L.r y)).length)
    (.of_forall fun i => (s.q i).rank_nullity f _ _)

end Operations

def Q : Carpet S where
  toCarpetData := L.toCarpetData
  map := L.map
  comap := L.comap
  right := L.right
  D := L.D
  full A := (L.full_total A).1
  rank_nullity := L.gap_map
  gc f x y := by rw [← gap_eq_zero, ← gap_eq_zero, L.gap_map]
  map_id x := ((L.r x).mp _).eq (L.r x) fun i => (s.q i).map_id _
  map_comp f g x := ((L.r x).mp _).eq (((L.r x).mp g).mp f)
    fun i => (s.q i).map_comp f g _
  map_zero A B x := ((L.r x).mp _).eq (L.bot B) fun i => (s.q i).map_zero A B _
  map_sub f g x := ((L.r x).mp _).le (((L.r x).mp f).sup ((L.r x).mp g))
    fun i => (s.q i).map_sub f g _
  rk_one := (L.rk 1).trans P.rk_one
  len_right x B := tendsto_nhds_unique_of_eventuallyEq
    ((L.r x).rt B).length ((L.r x).length.mul (L.top B).length)
    (.of_forall fun i => (s.q i).len_right _ B)
  right_top A B := ((L.top A).rt B).eq (L.top _) fun i => (s.q i).right_top A B
  right_sup x y B := (((L.r x).sup (L.r y)).rt B).eq
    (((L.r x).rt B).sup ((L.r y).rt B)) fun i => (s.q i).right_sup _ _ B
  right_one x := (((L.r x).rt 1).mp _).eq (L.r x) fun i => (s.q i).right_one _
  right_mul x B C := ((((L.r x).rt B).rt C).mp _).eq ((L.r x).rt _)
    fun i => (s.q i).right_mul _ B C
  right_map f x C := (((L.r x).mp f).rt C).eq (((L.r x).rt C).mp _)
    fun i => (s.q i).right_map f _ C
  map_whisker_right_le x g := (((L.r x).rt _).mp _).le ((L.r x).rt _)
    fun i => (s.q i).map_whisker_right_le _ g

lemma relaxed (A) :
    Deg.Relax s.U L.R (fun i => (s.q i).D A) (L.Q.D A) := L.relax A

lemma total (A) : L.Q.total A = P.total A := (L.full_total A).2

lemma band (hn : σ.N A) : L.Q.Band A 0 where
  upper hx := (L.bounds s.zero (fun i => (s.b i).band hn) hx).1
  lower hx := by
    rw [L.total]; exact (L.bounds s.zero (fun i => (s.b i).band hn) hx).2

/-- Simultaneous nested recovery, for passing mixed strip bounds. -/
lemma recover_pair {x y : L.Q.Cut A} (hx : L.Q.Reg x) (hy : L.Q.Reg y) (h : x ≤ y) :
    ∃ xs ys : s.Cuts A,
      Deg.Recover s.U L.R (fun i => (s.q i).D A) (L.Q.D A) xs x ∧
      Deg.Recover s.U L.R (fun i => (s.q i).D A) (L.Q.D A) ys y ∧
      ∀ i, xs i ≤ ys i := by
  obtain ⟨_, hx⟩ := (L.relaxed A).upper hx
  obtain ⟨_, hy⟩ := (L.relaxed A).upper hy
  obtain ⟨h₁, h₂⟩ := (L.relaxed A).recover_inf_sup
    (L.valCone A).repLat (ev_law s A) hx hy h
  exact ⟨_, _, h₁, h₂, fun i => inf_le_left.trans le_sup_left⟩

namespace R

variable {L} {xs xs' : s.Cuts A} {x x' : L.Q.Cut A} {ys : s.Cuts B} {y : L.Q.Cut B}

lemma map (hx : L.R xs x) (f : S.Hom A B) :
    L.R (fun i => (s.q i).map f (xs i)) (L.Q.map f x) := hx.mp f

lemma comap (hy : L.R ys y) (f : S.Hom A B) :
    L.R (fun i => (s.q i).comap f (ys i)) (L.Q.comap f y) := hy.co f

lemma right (hx : L.R xs x) (B) :
    L.R (fun i => (s.q i).right (xs i) B) (L.Q.right x B) := hx.rt B

lemma left (hy : L.R ys y) (A) :
    L.R (fun i => (s.q i).left A (ys i)) (L.Q.left A y) :=
  (hy.right A).map _

lemma box (hx : L.R xs x) (hy : L.R ys y) :
    L.R (fun i => (s.q i).box (xs i) (ys i)) (L.Q.box x y) :=
  (hx.right B).inf (hy.left A)

lemma strip (hx : L.R xs x) (hx' : L.R xs' x') (hy : L.R ys y) :
    L.R (fun i => (s.q i).strip (xs i) (xs' i) (ys i)) (L.Q.strip x x' y) :=
  (hx.right B).sup (hx'.box hy)

lemma block (hx : L.R xs x) (hy : L.R ys y) (u : S.Hom A C) (v : S.Hom B C) :
    L.R (fun i => (s.q i).block u v (xs i) (ys i)) (L.Q.block u v x y) :=
  (hx.map u).sup (hy.map v)

end R

def cut (x : P.Cut A) := L.lim (fun i => (s.b i).e.cut x)

lemma r_cut (x : P.Cut A) : L.R (fun i => (s.b i).e.cut x) (L.cut x) :=
  L.r_lim _

def e : P.Emb L.Q where
  cut := L.cut
  top A := (L.r_cut _).eq (L.top A) fun i => (s.b i).e.top A
  sup x y := (L.r_cut _).eq ((L.r_cut x).sup (L.r_cut y)) fun i => (s.b i).e.sup x y
  len_cut x := tendsto_nhds_unique_of_eventuallyEq (L.r_cut x).length tendsto_const_nhds
    (.of_forall fun i => (s.b i).e.len_cut x)
  map f x := (L.r_cut _).eq ((L.r_cut x).map f) fun i => (s.b i).e.map f x
  right x B := (L.r_cut _).eq ((L.r_cut x).right B) fun i => (s.b i).e.right x B

lemma r_e (x : P.Cut A) : L.R (fun i => (s.b i).e.cut x) (L.e.cut x) := L.r_cut x

lemma orth (x : L.Q.Cut A) (y : P.Cut B) : L.Q.Orth x (L.e.cut y) :=
  tendsto_nhds_unique_of_eventuallyEq ((L.r x).box (L.r_e y)).length
    ((L.r x).length.mul (L.r_e y).length) (.of_forall fun i => (s.b i).orth _ y)

end Cone

end OAI.NumberTheory.BSD.RADCOM.Carpet.Win
