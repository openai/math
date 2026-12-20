module

public import OAI.NumberTheory.BSD.C06.Transfer.State.Closure
import OAI.NumberTheory.BSD.Cat.Ultra.Exists

/-!
# Compactness and a maximum principle on regular states

Work with actual models (positive mass). Closed-set test: ultralimits
of normalized semantic lengths. Every ultrafilter (index Type 1)
has a limit; can choose a rich one (normalized, PP-full, generated).
Deduce an extreme value theorem.

Finally, in a nonempty closed locus stable under conditioning on
spectators, we can attain a rich state where conditioning on spectators
scales *all* ranks.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Transfer

open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj ShaFiniteness.AddSeed HeckeWeil.AR Filter
open scoped Topology

variable {N : Stage} [N.Tensor] {P : Shape N}

/-- A positive-mass regular model. -/
structure State (D : Calibration P) where
  C : Stage
  [strict : C.Strict]
  [bounded : C.Bounded]
  M : P.S.Model C
  reg : Regular D M
  pos : 0 < M.mass

attribute [instance] State.strict State.bounded

namespace State

variable {D : Calibration P}

structure Rich (x : State D) : Prop where
  one : x.M.mass = 1
  full : x.M.SynFull
  generates : x.M.Generates


variable {ι : Type 1} {d e : P.S.Obj}

/-- Convergence to unnormalized target lengths (which implies that
the target is normalized). -/
def LengthLimit (u : Ultrafilter ι) (x : ι → State D) {C : Stage} (M : P.S.Model C) : Prop :=
  ∀ ⦃d⦄ (U : Syn d),
    Tendsto (fun i => len (U.eval (x i).M) / (x i).M.mass) u (𝓝 (len (U.eval M)))

def rank (x : State D) (f : d ⟶ₚ e) : ℝ := (x.M.map f).rk / x.M.mass

namespace LengthLimit

variable {u : Ultrafilter ι} {x : ι → State D}
  {C : Stage} {M : P.S.Model C} (h : LengthLimit u x M)
include h

theorem rk (f : d ⟶ₚ e) :
    Tendsto (fun i => (x i).rank f) u (𝓝 (M.map f).rk) :=
  h ((⊤ : Syn d).map f)

theorem gap (U V : Syn d) :
    Tendsto (fun i => gap (U.eval (x i).M) (V.eval (x i).M) / (x i).M.mass)
      u (𝓝 (gap (U.eval M) (V.eval M))) := by
  simp only [HeckeWeil.AR.gap, sub_div]
  exact (h U).sub (h (U ⊓ V))

theorem one : M.mass = 1 := by
  have t : Tendsto (fun i => (x i).M.mass / (x i).M.mass) u (𝓝 M.mass) := h ⊤
  exact tendsto_nhds_unique t (tendsto_const_nhds.congr (fun i => (div_self (x i).pos.ne').symm))


theorem regular [C.Strict] : Regular D M :=
  Regular.of_rank (fun i => (x i).reg) (fun f g r he => by
    refine tendsto_nhds_unique (h.rk f) (((h.rk g).mul_const r).congr fun i => ?_)
    rw [rank, rank, he i, div_mul_eq_mul_div])

theorem retain (R : M.Retain) : LengthLimit u x R.model := by
  intro d U
  have hr : len (U.eval R.model) = len (U.eval M) := congrArg len (U.eval_retain M R)
  rw [hr]
  exact h U

end LengthLimit


theorem exists_limit (hp : P.Free) (u : Ultrafilter ι) (x : ι → State D) :
    ∃ y : State D, y.Rich ∧ LengthLimit u x y.M := by
  obtain ⟨C,_,_,Q,hq,hu⟩ := Transport.exists_ultra_scaled
    (fun i => (x i).C) u (s := fun i => (x i).M.mass⁻¹) (fun i => inv_pos.mpr (x i).pos)
  have := hu.strict
  have ha (d) : Q.adm (fun i => (x i).M.obj d) := by
    refine hu.adm ⟨D.dim d, Eventually.of_forall fun i => ?_⟩
    rw [(x i).reg.vol d, inv_mul_cancel_left₀ (x i).pos.ne']
  let M := Q.model (fun i => (x i).M) ha
  let l := Q.modelRoot (fun i => (x i).M) ha
  have ht : LengthLimit u x M := by
    intro d U
    simpa only [Cut.vol_sub, div_eq_inv_mul] using hu.tendsto_vol ((l.atObj d).sub (U.rel l))
  have := M.retainPP.bounded hp.small
  have hl := ht.retain M.retainPP
  exact ⟨⟨_, _, hl.regular, hl.one.symm ▸ zero_lt_one⟩,
    ⟨hl.one, M.retainPP_synFull, M.retainPP.generates⟩, hl⟩


def Closed (G : Set (State D)) : Prop :=
  ∀ ⦃ι : Type 1⦄ (u : Ultrafilter ι) (x : ι → State D) (y : State D),
    LengthLimit u x y.M → (∀ᶠ i in (u : Filter ι), x i ∈ G) → y ∈ G


theorem closed_univ : Closed (Set.univ : Set (State D)) :=
  fun _ _ _ _ _ _ => Set.mem_univ _

theorem Closed.inter {G H : Set (State D)} (hG : Closed G) (hH : Closed H) :
    Closed (G ∩ H) :=
  fun _ u x y l hx =>
    ⟨hG u x y l (hx.mono fun _ => And.left), hH u x y l (hx.mono fun _ => And.right)⟩

theorem closed_all {I : Sort*} {G : I → Set (State D)} (h : ∀ i, Closed (G i)) :
    Closed {x | ∀ i, x ∈ G i} :=
  fun _ u x y l hx i => h i u x y l (hx.mono fun _ hp => hp i)

theorem closed_rank (f : d ⟶ₚ e) {G : Set ℝ} (h : IsClosed G) :
    Closed {x : State D | x.rank f ∈ G} := by
  intro _ _ _ _ l hx
  rw [Set.mem_ofPred_eq, rank, l.one, div_one]
  exact h.mem_of_tendsto (l.rk f) hx



theorem compact (hp : P.Free) [Nonempty ι] [Preorder ι] [IsDirectedOrder ι]
    {G : ι → Set (State D)} (hc : ∀ i, Closed (G i))
    (hn : ∀ i, (G i).Nonempty) (h : Antitone G) :
    ∃ x : State D, x.Rich ∧ ∀ i, x ∈ G i := by
  choose x hx using hn
  obtain ⟨y,hr,l⟩ := exists_limit hp (Ultrafilter.of atTop) x
  exact ⟨y, hr, fun i => hc i _ _ _ l (Ultrafilter.of_le _ ((eventually_ge_atTop i).mono
    fun j hij => h hij (hx j)))⟩

theorem Closed.exists_rich {G : Set (State D)} (hc : Closed G)
    (hp : P.Free) (hn : G.Nonempty) : ∃ x : State D, x.Rich ∧ x ∈ G := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨y,hr,l⟩ := exists_limit hp (pure PUnit.unit) (fun _ => x)
  exact ⟨y,hr,hc _ _ _ l (Eventually.of_forall fun _ => hx)⟩


/-- An upper semicontinuous function to a linear order attains its
maximum over a nonempty closed set. -/
theorem maximum (hp : P.Free) {G : Set (State D)} (hc : Closed G) (hn : G.Nonempty)
    {α : Type} [LinearOrder α] (f : State D → α)
    (hf : ∀ a, Closed {x | a ≤ f x}) :
    ∃ x ∈ G, ∀ y ∈ G, f y ≤ f x := by
  have : Nonempty (f '' G) := (hn.image f).to_subtype
  let H (a : ULift.{1} (f '' G)) := G ∩ {x | a.down.val ≤ f x}
  have hh (a) : (H a).Nonempty := by
    obtain ⟨x,hx,e⟩ := a.down.property
    exact ⟨x,hx,e.ge⟩
  obtain ⟨x,_,hx⟩ := compact hp (fun _ => hc.inter (hf _)) hh
    (fun a b hab _ hy => ⟨hy.1, le_trans (show a.down.val ≤ b.down.val from hab) hy.2⟩)
  exact ⟨x, (hx (Classical.ofNonempty)).1, fun y hy => (hx ⟨_,y,hy,rfl⟩).2⟩


section

variable [WallMeetGap]

@[implicit_reducible]
def condition (x : State D) (A : Cell d) (ha : 0 < A.mass x.M) : State D where
  C := x.C
  M := A.grade x.M
  reg := x.reg.regular_grade x.pos A
  pos := by rwa [Model.mass_grade]

def Stable (G : Set (State D)) : Prop :=
  ∀ ⦃x⦄, x ∈ G → ∀ ⦃d⦄, D.Spectator d → ∀ (A : Cell d) ha, x.condition A ha ∈ G

variable {G : Set (State D)}

theorem Stable.rank_min (hs : Stable G) (f : d ⟶ₚ e) (r : ℝ)
    (h : ∀ x ∈ G, r ≤ x.rank f)
    {x} (hx : x ∈ G) (hr : x.rank f = r) {z} (hz : D.Spectator z) (A : Cell z) :
    A.grank x.M f = A.mass x.M * r := by
  refine x.reg.sandwich_rk hz.pos.le f r ?_ ?_ A
  · rw [mul_comm]
    exact ((div_eq_iff x.pos.ne').mp hr).le
  · intro B
    rcases (B.mass_nonneg x.M).eq_or_lt with h0|hp
    · rw [← h0, zero_mul]; exact Hom.rk_nonneg _
    rw [mul_comm]
    have k := (le_div_iff₀ (x.condition B hp).pos).mp (h _ (hs hx hz B hp))
    rwa [show (x.condition B hp).M.mass = _ from Model.mass_grade B x.M] at k


theorem Stable.minimizers (hs : Stable G) (f : d ⟶ₚ e) (r : ℝ)
    (h : ∀ x ∈ G, r ≤ x.rank f) :
    Stable (G ∩ {x | x.rank f = r}) := by
  intro x hx z hz A ha
  refine ⟨hs hx.1 hz A ha, (div_eq_iff (x.condition A ha).pos.ne').mpr ?_⟩
  rw [show (x.condition A ha).M.mass = _ from Model.mass_grade A x.M, mul_comm]
  exact hs.rank_min f r h hx.1 hx.2 hz A

/-- Ranks are all invariant upon conditioning on spectators. -/
def Balanced (x : State D) : Prop :=
  ∀ ⦃d⦄, D.Spectator d → ∀ (A : Cell d), x.M.ScaleTo (A.grade x.M) (A.mass x.M)

theorem Stable.balanced (hs : Stable G) {x} (hx : x ∈ G) (ho : x.M.mass = 1)
    (hr : ∀ {d e : P.S.Obj} (f : d ⟶ₚ e), ∀ y ∈ G, y.rank f = x.rank f) :
    x.Balanced := by
  intro d hd A
  constructor
  intro _ _ f
  simpa only [Cell.grank, rank, ho, div_one, mul_comm] using
    hs.rank_min f _ (fun y hy => (hr f y hy).ge) hx rfl hd A

end


private theorem zorn [WallMeetGap] (hp : P.Free) {G : Set (State D)}
    (hc : Closed G) (hn : G.Nonempty) (hs : Stable G)
    (K : ι → Set (State D)) (hk : ∀ i, Closed (K i)) :
    ∃ H ⊆ G, Closed H ∧ H.Nonempty ∧ Stable H ∧
      ∀ i, (H ∩ K i).Nonempty → Stable (H ∩ K i) → H ⊆ K i := by
  let T (s : Set ι) := G ∩ {x | ∀ i : s, x ∈ K i}
  have tm : Antitone T := fun _ _ h _ hx => ⟨hx.1, fun i => hx.2 ⟨_,h i.property⟩⟩
  have tc (s) : Closed (T s) := hc.inter (closed_all (fun i => hk i))
  let A := {s | (T s).Nonempty ∧ Stable (T s)}
  have ae : ∅ ∈ A := by simp [A,T,hn,hs]
  have chain (c : Set (Set ι)) (hc : c ⊆ A) (h : IsChain (· ⊆ ·) c) (hne : c.Nonempty) :
      ∃ u ∈ A, ∀ s ∈ c, s ⊆ u := by
    have : Nonempty c := hne.to_subtype
    have : IsDirectedOrder c := DirectedOn.isDirectedOrder h.directedOn
    let s₀ := Classical.ofNonempty (α := c)
    have m {x} : x ∈ T (⋃₀ c) ↔ ∀ s : c, x ∈ T s :=
      ⟨fun hx s => tm (Set.subset_sUnion_of_mem s.property) hx, fun hx =>
        ⟨(hx s₀).1, by
          rintro ⟨i,s,hc,hi⟩; exact (hx ⟨s,hc⟩).2 ⟨i,hi⟩⟩⟩

    obtain ⟨x,_,hx⟩ := compact hp (fun s : c => tc s) (fun s => (hc s.property).1)
      (fun _ _ h => tm h)
    refine ⟨⋃₀ c, ⟨⟨x,m.mpr hx⟩, ?_⟩, fun _ => Set.subset_sUnion_of_mem⟩
    intro y hy d hd B hb
    exact m.mpr fun s => (hc s.property).2 (m.mp hy s) hd B hb
  obtain ⟨a,_,ha,hmax⟩ := zorn_subset_nonempty A chain ∅ ae
  refine ⟨T a, Set.inter_subset_left, tc a, ha.1, ha.2, ?_⟩
  intro i hn hs
  have he : T (insert i a) = T a ∩ K i := by
    ext x
    refine ⟨fun h => ⟨tm (Set.subset_insert ..) h, h.2 ⟨_,Set.mem_insert ..⟩⟩,
      fun h => ⟨h.1.1, ?_⟩⟩
    rintro ⟨_,rfl|hj⟩
    · exact h.2
    · exact h.1.2 ⟨_,hj⟩
  have hi : insert i a ∈ A := ⟨he.symm ▸ hn, he.symm ▸ hs⟩
  exact fun _ hx => hx.2 ⟨i, hmax hi (Set.subset_insert ..) (Set.mem_insert ..)⟩


private theorem rank_iso (x : State D) (f : d ⟶ₚ e)
    {d' e'} (p : d ≅ₚ d') (q : e ≅ₚ e') :
    x.rank (q.hom ∘ₚ f ∘ₚ p.symm.hom) = x.rank f := by
  rw [rank, rank, Model.map_comp, Model.map_comp,
    ← x.M.mapIso_hom, Obj.Iso.rk_post, ← x.M.mapIso_hom, Obj.Iso.rk_pre]

theorem exists_balanced [WallMeetGap] (hp : P.Free) {G : Set (State D)}
    (hc : Closed G) (hn : G.Nonempty) (hs : Stable G) :
    ∃ x ∈ G, x.Rich ∧ x.Balanced := by
  obtain ⟨I,Y,hY⟩ := hp.small
  let K : ((i : I) × (j : I) × (Y i ⟶ₚ Y j) × ℝ) → Set (State D) :=
    fun t => {x | x.rank t.2.2.1 = t.2.2.2}
  have hk (t) : Closed (K t) :=
    closed_rank _ (isClosed_singleton (x := t.2.2.2))
  obtain ⟨H,hg,hc',hn',hs',hm⟩ := zorn hp hc hn hs K hk
  obtain ⟨x,hr,hx⟩ := hc'.exists_rich hp hn'
  refine ⟨x,hg hx,hr,hs'.balanced hx hr.one ?_⟩
  intro d e f y hy
  obtain ⟨i,⟨p⟩⟩ := hY d
  obtain ⟨j,⟨q⟩⟩ := hY e
  let g := q.hom ∘ₚ f ∘ₚ p.symm.hom

  obtain ⟨z,hz,hmin⟩ := maximum hp hc' hn' (α := OrderDual ℝ) (fun z => z.rank g)
    (fun _ => closed_rank g isClosed_Iic)
  have Hfix : H ⊆ {w | w.rank g = z.rank g} :=
    hm ⟨i,j,g,z.rank g⟩ ⟨z,hz,rfl⟩ (hs'.minimizers g _ hmin)
  rw [← rank_iso y f p q, ← rank_iso x f p q]
  exact Eq.trans (Hfix hy) (Eq.symm (Hfix hx))

end State
end OAI.NumberTheory.BSD.Transfer
