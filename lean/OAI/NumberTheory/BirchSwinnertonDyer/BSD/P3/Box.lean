module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Shade
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Beacon

/-!
# Rectangular phase rank
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3

open OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits MeasureTheory Filter
open SharedCat SharedCat.QSlot P2
open scoped ENNReal NNReal Cut
variable {p : Nat.Primes}
variable {I : Type}
local notation "T" => Twist I (RefinedPole p) Seam
open PhaseActions PhaseEvents
open Duration (piece)



def stroke : Cut (Duration p) →+o Cut (RefinedPole p) where
  toFun d := ⟨RefinedPole.ofDuration d.val, _root_.map_nonneg _ d.2⟩
  map_zero' := Subtype.ext (_root_.map_zero _)
  map_add' _ _ := Subtype.ext (_root_.map_add ..)
  monotone' := fun _ _ h => RefinedPole.ofDuration.monotone' h

lemma durationPin_eq [Finite I] [LinearOrder I] (i : I) (d : Cut (Duration p)) :
    durationPin i d = (unaryCut i (stroke d) : Cut T) := rfl

lemma gate_duration [Finite I] [LinearOrder I] (i : I) (d : Cut (Duration p)) :
    Gate Twist.rectangleHom i (durationPin i d : Cut T) := ⟨stroke d,rfl⟩

lemma Shaded.slot_one [Finite I] [LinearOrder I] {M : Type*} [Category* M] [Preadditive M]
    {X : Sh I T (Obj M)}
    {i : I} {E : Events (Phase p) (TowerEnd X [expPin p i 1])}
    (h : Shaded E) {s} (hs : MeasurableSet s) {d : Cut (Duration p)} {qs}
    (l : Live X [expPin p i 1] qs)
    (k : Killed (QSlot X qs) (durationPin i (piece s d))) :
    TowerEnd.slot qs l (E s) = 1 := by
  have e := h hs (piece s d) _ l k
  have z : piece sᶜ (piece s d) = 0 := by simp [← Duration.piece_inter hs.compl hs]
  rw [z, _root_.map_zero] at e
  exact e.of_zero_right


lemma split_slot [Finite I] [LinearOrder I] {M : Type*} [Category* M] [Preadditive M]
    {X : Sh I T (Obj M)}
    {ps qs rs} (a : TowerEnd X ps)
    (l : Live X ps qs) (r : Restr X qs rs)
    (hk : ∀ t, Kills (QSlot X qs) rs ((TowerEnd.slot qs l a).app t))
    (hone : TowerEnd.slot rs (l.res r) a = 1) :
    ∃ g, res X _ _ r ≫ g = TowerEnd.slot qs l a ∧ g ≫ res X _ _ r = 𝟙 _ := by
  obtain ⟨g,h⟩ : ∃ g, res X _ _ r ≫ g = TowerEnd.slot qs l a :=
    ⟨_,(res_isQuotient r).fac_descNat _ hk⟩
  refine ⟨g,h,?_⟩
  rw [← cancel_epi (res X _ _ r), ← Category.assoc, h, ← TowerEnd.res_slot, hone]
  rfl

private lemma PhaseSetting.live_list [Finite I] [LinearOrder I] {M : Type*} [Category* M] [Preadditive M]
    {X : Sh I T (Obj M)}
    (l : List I) (qs) :
    Live X (l.map fun i => expPin p i 1) qs ↔ Live X (l.map fun i => window p i 1) qs := by
  have h i : Nil (QSlot X qs) (expPin p i 1) ↔ Nil (QSlot X qs) (window p i 1) := by
    simpa only [Live,List.mem_singleton,forall_eq] using live_expPin_iff (X := X) (i := i) (qs := qs)
  simp only [Live,List.forall_mem_map,h]

variable [Finite I] [LinearOrder I]
variable {M A : Type*} [Category* M] [Category* A] [Preadditive M] [Abelian A] [LengthInf A]
variable {X : Sh I (Twist I (RefinedPole p) Seam) (Obj M)} {Q : Obj M ⥤ A}
variable {c : ℝ} {S : Sounder X Q c}

@[simp]
lemma ticket_duration (i : I) (d : Cut (Duration p)) :
    ticket (durationPin i d : Cut T) = mass d.val := by
  rw [durationPin_eq,ticket_unary]
  change mass (RefinedPole.ofDuration _) = _
  simp

lemma gates_duration (l : List I) (d : I → Cut (Duration p)) :
    Gates Twist.rectangleHom l (l.map fun i => (durationPin i (d i) : Cut T)) := by
  simp
  exact fun _ _ => gate_duration ..

lemma Duration.mass_piece_window {s : Set (Phase p)} (hs : MeasurableSet s) (w : ℝ≥0) :
    mass (piece s (window p w)).val = volume.real s * mass (window p w).val := by
  simp [piece, window]
  exact mass_indicator hs _


lemma Sounder.phaseSetting (S : Sounder X Q c)
    (h : TowerEnd.Setting ((atlas (RefinedPole p)).rays I Seam) Q X) :
    PhaseSetting X Q where
  setting := h
  regular l hl w := S.regular_gates (gates_duration ..) hl
  cart i qs hr d e hd := by
    have k : apart (stroke d).val (stroke e).val := ⟨by simp [stroke], hd⟩
    exact (S.sheaf.qslot qs).cartSq (SlotAcyclic.qslot (S.frame.cr i k) hr).nonneg

lemma rank_split_slot [Q.Additive] {ps qs rs} (a : TowerEnd X ps)
    (l : Live X ps qs) (r : Restr X qs rs)
    (hk : ∀ t, Kills (QSlot X qs) rs ((TowerEnd.slot qs l a).app t))
    (hone : TowerEnd.slot rs (l.res r) a = 1) (t : T) :
    erk (TowerEnd.probe Q qs l t a).coeHom = elen (Q.obj ((Γ (QSlot X rs)).obj t)) := by
  obtain ⟨g,h,h'⟩ := split_slot a l r hk hone
  let f := Q.map ((Γmap g).app t)
  let π := Q.map ((Γmap (res X _ _ r)).app t)
  have eq : f ≫ π = 𝟙 _ := by
    rw [← Q.map_comp, ← NatTrans.comp_app, ← Γmap_comp, h',Γmap_id,NatTrans.id_app,Q.map_id]
  have : Mono f := (SplitMono.mk π eq).mono
  have : Epi π := (SplitEpi.mk f eq).epi
  have : π ≫ f = (TowerEnd.probe Q qs l t a).coeHom := by
    rw [← Q.map_comp, ← NatTrans.comp_app, ← Γmap_comp,h]; rfl
  rw [← this,erk_comp_mono,erk_of_epi]

namespace PhaseSetting

local notation "allI" => (Function.Embedding.refl I)
local notation "tower" => TowerEnd X (axes p allI)
variable (P : PhaseSetting X Q)

def weather (i : I) : Events (Phase p) tower :=
  (P.event i).map (TowerEnd.widen (single_subset_axes p allI i))

structure Tile (s : I → Set (Phase p)) (a : tower) : Prop where
  sub (i : I) : a * P.weather i (s i) = a
  one (qs) (l : Live X (axes p allI) qs)
    (h : ∀ i, TowerEnd.slot qs l (P.weather i (s i)) = 1) :
    TowerEnd.slot qs l a = 1

lemma tile_single (i : I) {s} :
    P.Tile (fun j => if j = i then s else Set.univ) (P.weather i s) where
  sub j := by
    split
    · subst j; exact (P.weather i).mul_self s
    · simp
  one qs l h := by simpa using h i

lemma tile_joint (E : Events (I → Phase p) tower)
    (evals : ∀ i {s}, MeasurableSet s → E ((fun f => f i) ⁻¹' s) = P.weather i s)
    {s} (hs : ∀ i, MeasurableSet (s i)) :
    P.Tile s (E (Set.univ.pi s)) := by
  have m (i) : MeasurableSet ((fun f : I → Phase p => f i) ⁻¹' s i) :=
    (hs i).preimage (measurable_pi_apply i)
  constructor
  · intro i
    rw [← evals i (hs _), ← E.inter (MeasurableSet.univ_pi hs) (m i),
      Set.inter_eq_left.mpr (show Set.univ.pi s ⊆ (fun f => f i) ⁻¹' s i from fun _ h => h i trivial)]
  · intro qs l h
    generalize hu : (Set.univ : Set I) = u
    clear hu
    induction u, u.toFinite using Set.Finite.induction_on with
    | empty => simp
    | @insert i u _ _ ih =>
      rw [Set.insert_pi, E.inter (m i) (MeasurableSet.pi (Set.to_countable _) (fun _ _ => hs _)),
        map_mul,evals i (hs _),h,ih,mul_one]

end PhaseSetting

lemma Sounder.Beacon.box (B : S.Beacon)
    [Fintype I] (l : List I) (n : l.Nodup) (m : ∀ i, i ∈ l)
    (d : I → Cut (Duration p)) (t : T) :
    elen (Q.obj ((Γ (QSlot X (l.map fun i => durationPin i (d i)))).obj t)) =
      ENNReal.ofReal c * ∏ i, ENNReal.ofReal (mass (d i).val) := by
  have g := gates_duration l d
  have h := B.flat g n m t
  simp only [List.map_map, Function.comp_def, ticket_duration] at h
  have ml (i : I) : 0 ≤ mass (d i).val := _root_.map_nonneg _ (d i).2
  have e : Finset.univ = l.toFinset := by ext; simp [m]
  rw [← List.prod_toFinset _ n, ← e] at h
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => ml i),
    ← ENNReal.ofReal_mul' (Finset.prod_nonneg (fun i _ => ml i)),← h]
  exact (ENNReal.ofReal_toReal (S.gauge _ (S.regular_gates g n) t)).symm

namespace PhaseSetting

local notation "allI" => (Function.Embedding.refl I)
local notation "tower" => TowerEnd X (axes p allI)
variable (P : PhaseSetting X Q)
variable [Q.Additive]

lemma tile_rank [Fintype I] (B : S.Beacon) {s : I → Set (Phase p)}
    {a : tower} (ha : P.Tile s a) (hs : ∀ i, MeasurableSet (s i))
    (qs) (hq : FullBox qs) (t : T) :
    erk (TowerEnd.probe Q qs (hq.live_axes _) t a).coeHom =
      elen (Q.obj ((Γ (QSlot X qs)).obj t)) * ∏ i, volume (s i) := by
  obtain ⟨l,n,m,w,e⟩ := hq
  let d i := Duration.window p (w i)
  let d' i := piece (s i) (d i)
  let rs := l.map fun i => (durationPin i (d' i) : Cut T)
  have e' : qs = l.map fun i => durationPin i (d i) := by simpa [d,durationPin_window]
  have k i : Killed (QSlot X qs) (durationPin i (d i)) :=
    killed _ (e' ▸ List.mem_map.mpr ⟨i,m i,rfl⟩)
  have k' i : Killed (QSlot X rs) (durationPin i (d' i)) :=
    killed _ (List.mem_map.mpr ⟨i,m i,rfl⟩)
  have r : Restr X qs rs := by
    rw [e']
    intro _ hx
    obtain ⟨i,-,rfl⟩ := List.mem_map.mp hx
    exact (k' i).mono ((durationPin i).monotone' (Duration.piece_le ..))
  rw [rank_split_slot _ _ r]
  · rw [e',B.box l n m d,B.box l n m d',mul_assoc,← Finset.prod_mul_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [Duration.mass_piece_window (hs i), ENNReal.ofReal_mul measureReal_nonneg,
      ofReal_measureReal (measure_ne_top volume (s i)),mul_comm]
  · intro x _ hx
    obtain ⟨i,-,rfl⟩ := List.mem_map.mp hx
    rw [← ha.sub i,map_mul,End.mul_def,NatTrans.comp_app,← Category.assoc]
    have z := (P.shaded i).kill (hs i) (d i) qs (live_expPin X i _ (k i)) (k i) x
    exact (congrArg (· ≫ _) z).trans (zero_comp ..)
  · exact ha.one _ _ (fun i => (P.shaded i).slot_one (hs i) (live_expPin X i _ (k' i)) (k' i))

lemma event_fullLaw (B : S.Beacon) (i : I) : FullLaw Q (P.event i) := by
  let := Fintype.ofFinite I
  intro qs hq l t s hs
  have m j : MeasurableSet (if j = i then s else Set.univ) := by split; assumption; exact .univ
  have h := P.tile_rank B (P.tile_single i) m qs hq t
  simpa [apply_ite volume] using! h

end PhaseSetting

namespace PhaseSetting

open scoped Topology ERankMetric

private lemma detect_level (S : Sounder X Q c) {l : List I} (n : l.Nodup) (k : ℕ) (t : T) :
    ∃ qs, FullBox qs ∧ ∃ r : Restr X (level (l.map fun i => window p i 1) k) qs,
      Mono ((Γmap (res X _ _ r)).app t) := by
  obtain ⟨a,ha⟩ := t.seam.exists_fits
  let b := a + t.width
  let w i := if i ∈ l then (k : ℝ≥0) else (b i / Phase.period p).toNNReal
  let f i := (window p i (w i) : Cut T)
  have eq : level (l.map fun i => window p i 1) k = l.map f := by
    rw [level,List.map_map]
    refine List.map_congr_left (fun i hi => ?_)
    rw [Function.comp_apply,← map_nsmul]
    change window p i _ = window p i _
    exact congrArg _ (by simp [w,hi])
  rw [eq]
  let m := (order I).filter (· ∉ l)
  have mem i : i ∈ m ↔ i ∉ l := by simp [m]
  have nodup : (m++l).Nodup :=
    (nodup_order.filter _).append n (fun i => (mem i).mp)
  refine ⟨m.map f ++ l.map f, ⟨m++l,nodup,by simp [mem, not_or_of_imp],w,by simp [f]⟩,
    killed_of_subset _ (List.subset_append_right ..), S.frame.gates_detect S.sheaf ?_ ha ?_ nodup⟩
  · simp
    exact fun _ _ => ⟨_,window_eq_unary ..⟩
  · simp
    intro i hi
    refine ⟨trivial,_,window_eq_unary ..,?_⟩
    change b i ≤ mass (windowPole (RefinedPole p) p (w i)).val
    simp [Sounder.windowPole_pinCut,w,(mem i).mp hi]

    exact (div_le_iff₀ (Phase.period_pos p)).mp (le_max_left ..)

variable [Q.Additive] (P : PhaseSetting X Q) (S : Sounder X Q c)
include P S

lemma tendsto_full {l : List I} (n : l.Nodup)
    {α : Type*} {u : Filter α} (f : α → TowerEnd X (l.map fun i => expPin p i 1))
    (h : ∀ qs, FullBox qs → ∀ live t,
      Tendsto (fun i => erk (TowerEnd.probe Q qs live t (f i)).coeHom) u (𝓝 0)) :
    letI := TowerEnd.rank Q X (l.map fun i => expPin p i 1)
    Tendsto f u (𝓝 0) := by
  let := TowerEnd.rank Q X (l.map fun i => expPin p i 1)
  let := TowerEnd.rank Q X (l.map fun i => window p i 1)
  have := P.setting.left
  let g i := TowerEnd.restrict (fun qs => (live_list l qs).mpr) (f i)
  suffices e : Tendsto g u (𝓝 0) by
    have c := P.setting.continuous_restrict (P.regular_exp_list l n 1) (fun qs => (live_list l qs).mp)
    simpa only [_root_.map_zero] using! (c.tendsto 0).comp e
  rw [TowerEnd.tendsto_rank_iff]
  intro k t
  obtain ⟨qs,hq,r,m⟩ := detect_level S n k t
  rw [_root_.map_zero,tendsto_iff_edist_tendsto_0]
  have lv := Live.level X (l.map fun i => window p i 1) k
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h qs hq ((live_list l _).mpr (lv.res r)) t) (fun _ => bot_le) (fun i => ?_)
  rw [edist_end_eq_erk,sub_zero]
  change erk (Q.map ((TowerEnd.gamma _ lv t) (g i)).coeHom) ≤
    erk (Q.map ((TowerEnd.gamma qs (lv.res r) t) (g i)).coeHom)
  rw [← erk_comp_mono _ (Q.map ((Γmap (res _ _ _ r)).app t)),← Q.map_comp,
    ← TowerEnd.res_gamma,Q.map_comp]
  exact erk_comp_le_right ..

lemma null_full {J : Type} [Finite J] (a : J ↪ I)
    {Ω : Type*} [MeasureSpace Ω] {E : Events Ω (TowerEnd X (axes p a))}
    (hE : FullLaw Q E) {s} (hs : MeasurableSet s) (h : volume s = 0) : E s = 0 := by
  revert E
  have eq : axes p a = (((order J).map a).map fun i => expPin (S := Seam) p i 1) := by
    rw [List.map_map]; rfl
  rw [eq]
  intro E hE
  let := TowerEnd.rank Q X (((order J).map a).map fun i => expPin p i 1)
  have n := nodup_order.map a.injective
  have := P.setting.t2 (P.regular_exp_list _ n 1)
  apply tendsto_nhds_unique (f := fun _ : Unit => E s) (l := ⊤) tendsto_const_nhds
  apply P.tendsto_full (S := S) n
  intro qs hq l t
  rw [hE qs hq l t hs,h,mul_zero]
  exact tendsto_const_nhds

end PhaseSetting
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3
