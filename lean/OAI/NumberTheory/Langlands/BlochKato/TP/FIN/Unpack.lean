module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Console
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Tags

/-!
# Unpacking an edge

Wide tag lands in the observable pile precisely when it splits and
its hot piece has acceptable loads. The edge amplitude subspace maps
into that subgroup, and in the strict calculation we're forced into
it at p. Lifting from loads to sections is a separate argument
requiring interpolation; this file is only the principal-part side.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN
open Studio Local CMP

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {A : Stage K} {p : ℕ} [Fact p.Prime]
  {I : Type} [Fintype I] [DecidableEq I]
open Function
open scoped NNReal

lemma Node.Handle.turned_surj {R : Type} [Ring R] {N : Node K R} {p : ℕ} {T}
    (h : N.Handle p T) {u y}
    (t : N.Turn u N.x y) (s : N.Turn u y N.x)
    {d e} (i : e ≤ d) (hv : e u.v = d u.v) :
    Surjective (((N.up i).tail u y).L p) := by
  have st : Surjective ((t.tail e).L p) := by
    intro z
    use (s.tail e).L p z
    rw [←LinearMap.comp_apply, ←Tower.Hom.comp_L,
      s.tail_trans, Turn.tail_self, Tower.Hom.id_L]
    rfl
  intro z
  obtain ⟨y,rfl⟩ := st z
  obtain ⟨x,rfl⟩ := h.up_surj i hv y
  refine ⟨(t.tail d).L p x, ?_⟩
  rw [←LinearMap.comp_apply, ←Tower.Hom.comp_L, ←t.tail_up,
    Tower.Hom.comp_L]; rfl


lemma Beam.Fits.map_range {R : Type} [Ring R] {N M : Node K R}
    {d d' e e'} {a : Beam N d M e} {b : Beam N d' M e'}
    (h : a.Fits b) {p : ℕ} {u x} (i : d' ≤ d) (j : e' ≤ e)
    (s : Surjective (((N.up i).tail u x).L p)) :
    (LinearMap.range ((a.tail u x).L p)).map (((M.up j).tail u x).L p) =
      LinearMap.range ((b.tail u x).L p) := by
  rw [←LinearMap.range_comp, ← Tower.Hom.comp_L, h.tail u x i j,
    Tower.Hom.comp_L, LinearMap.range_comp, LinearMap.range_eq_top.mpr s,
    Submodule.map_top]

namespace Bench

variable {Q : Bench A p I} {ok : Holes → Holes → Prop} {g : Q.Cool ok}
    {P : Q.Principal} {k : ℝ}

lemma Cool.night_near (g : Q.Cool ok) : g.night ≠ g.near := by
  refine Ne.symm ((g.is_day _).mpr ?_)
  change (rat p).toPlace ≠ arch
  intro h
  cases h

abbrev opened (Q : Bench A p I) (v : Q.Places) (e : Edge Q.J) (h h') :=
  LinearMap.range (((Q.east e (Q.hot h')).tail v.u e.x).L p) ⊔
    LinearMap.range (((Q.west e (Q.hot h) (Q.hot h')).tail v.u e.x).L p)

abbrev toHot (Q : Bench A p I) (v : Q.Places) (e) (h : ℝ≥0) :=
  ((Q.y e).rise (Q.hot_le_cold (h := h)) v.u).L p


variable {h h' : ℝ≥0} {T : Ob A.E.R}

lemma Cool.opened (g : Q.Cool ok) (e) (a : ok (Q.hot h) (Q.hot h'))
    {v : Q.Places} (hv : v ≠ g.night) :
    (Q.exposed v e).map (Q.toHot v e h') = Q.opened v e h h' := by
  have hw := (g.is_day v).mp hv
  have m := g.toRig.held
  erw [exposed, Bench.opened, Submodule.map_sup]
  exact congrArg₂ (· ⊔ ·)
    ((Q.fits_east e _ _).map_range (x := e.x) Q.hot_le_cold Q.hot_le_cold
      ((m.mx e).up_surj _ (Q.hot_ne hw)))
    ((Q.fits_west e (g.fits e g.access.cold a)).map_range Q.hot_le_cold Q.hot_le_cold
      ((m.my e).turned_surj (g.toRig.turn e .a v.u)
        (g.toRig.unturn e .a v.u) _ (Q.hot_ne hw)))

abbrev Report.warm (r : Report g T) (e h) (v : Q.Places) :=
  ((r.antenna v).edge e).map (Q.toHot v e h)


variable {r : Report g T}

lemma Report.Works.warm (b : r.Works) (e) (a : ok (Q.hot h) (Q.hot h'))
    {v : Q.Places} (hv : v ≠ g.night) :
    Q.opened v e h h' ≤ r.warm e h' v := by
  rw [←g.opened e a hv]
  exact Submodule.map_mono (b.reveals v e)

lemma Report.Strict.warm (s : r.Strict) (e) (a : ok (Q.hot h) (Q.hot h')) :
    r.warm e h' g.near ≤ Q.opened g.near e h h' := by
  rw [Report.warm, Report.here, ←g.opened e a g.night_near.symm]
  exact Submodule.map_mono (s.edge e)

lemma Principal.all_night (P : Q.Principal) (r : Report g T) (e) :
    (P.y e Q.cold).room g.night ≤ P.logY r e g.night := by
  rintro _ ⟨x,rfl⟩
  refine ⟨x,?_,rfl⟩
  rw [r.there g.night_near]
  trivial


private lemma log_map {R V : Type} [Ring R] {P : Ob R} {W H : Wharf P V} {f v k}
    (h : W.Flight H f LinearMap.id v k) (m : Submodule R (W.C v)) :
    m.map (W.ins v) = (m.map k).map (H.ins v) := by
  have eq : (H.ins v).comp k = W.ins v := LinearMap.ext h.ins
  rw [←Submodule.map_comp, eq]

private lemma separated {R V : Type} [Ring R] [Fintype V] {P : Ob R}
    {W H S C : Wharf P V} {v h s} (b : W.Box H S C v h s)
    (m : V → Submodule R P) (l : ∀ i, Submodule R (H.C i))
    (warm : ∀ i, m i = (l i).map (H.ins i)) (night : m v = C.room v) (z) :
    W.tag v z ∈ pile m ↔
    ∃ y t, h y + s t = z ∧ ∀ i, i ≠ v → H.load i y ∈ l i := by
  constructor
  · exact b.peel z m l (fun i _ => (warm i).le) (night.le.trans b.infiniteRoom.ge)
  · rintro ⟨y,t,rfl,hy⟩
    rw [map_add,b.hot_tag]
    exact add_mem (b.hot.pile v y (fun i hi => (warm i).ge ⟨_,hy i hi,rfl⟩))
      (single_pile m v (night.ge (b.stakeTag t)))

namespace Principal.Complete
variable (c : P.Complete g k) {w}
include c

lemma warm (r : Report g T) (e h v) :
    P.logY r e v = (r.warm e h v).map ((P.y e (Q.hot h)).ins v) :=
  log_map (c.widen (Site.long e) .b' Q.cold_here
    (Q.hot_here g.infinity (h := h)) Q.hot_le_cold v) ((r.antenna v).edge e)

lemma unpack (r : Report g T) (e) (d : Q.Dummy w) (z) :
    (P.y e (Q.wide w h)).tag g.night z ∈ pile (P.logY r e) ↔
      ∃ y s, ((Q.y e).up Q.wide_le_hot).Γ.L p y +
        ((Q.y e).up Q.wide_le_stake).Γ.L p s = z ∧
      ∀ v : Q.Places, v ≠ g.night →
        ((Q.y e).load (Q.hot h) v.u e.x).L p y ∈ r.warm e h v :=
  separated (c.box (Site.long e) .b' d h) _ _ (c.warm r e h)
    (le_antisymm (P.logY_le r e _) (P.all_night r e)) z

theorem ample (b : r.Works) (d : Q.Dummy w) (a : ok (Q.hot h) (Q.hot h'))
    (e x y s) :
    (P.y e (Q.wide w h')).tag g.night
      (((Q.y e).up Q.wide_le_hot).Γ.L p
        ((Q.east e (Q.hot h')).Γ.L p x + (Q.west e (Q.hot h) (Q.hot h')).Γ.L p y) +
        ((Q.y e).up Q.wide_le_stake).Γ.L p s) ∈ pile (P.logY r e) := by
  refine (c.unpack r e d _).mpr ⟨_,_,rfl,fun v hv => b.warm e a hv ?_⟩
  rw [map_add, Beam.loadL, Beam.loadL]
  exact Submodule.mem_sup.mpr ⟨_,⟨_,rfl⟩,_,⟨_,rfl⟩,rfl⟩

theorem open_tag (s : r.Strict) (d : Q.Dummy w) (a : ok (Q.hot h) (Q.hot h'))
    (e z) (mem : (P.y e (Q.wide w h')).tag g.night z ∈ pile (P.logY r e)) :
    ∃ y t, ((Q.y e).up Q.wide_le_hot).Γ.L p y +
        ((Q.y e).up Q.wide_le_stake).Γ.L p t = z ∧
      ((Q.y e).load (Q.hot h') (tuner p) e.x).L p y ∈ Q.opened g.near e h h' := by
  obtain ⟨y,t,rfl,hy⟩ := (c.unpack r e d z).mp mem
  exact ⟨_,_,rfl,s.warm e a (hy _ g.night_near.symm)⟩

end Principal.Complete


private lemma peel_pi {R ι V : Type} [Ring R] [Fintype V] {X : ι → Ob R}
    (m : ∀ i, V → Submodule R (X i)) (x : ∀ i, X i) :
    x ∈ pile (fun v => Submodule.pi Set.univ fun i => m i v) ↔
      ∀ i, x i ∈ pile (m i) := by
  rw [pile_pi m]
  exact ⟨fun h i => h i trivial, fun h i _ => h i⟩

namespace Console
variable {E : Ob A.E.R} (C : Console g E) {w}

def a (w h) : (∀ x, ((Q.vm x).Γ (Q.wide w h)).L p) →ₗ[A.E.R] C.P.VP :=
  LinearMap.pi fun x => (C.P.vm x (Q.wide w h)).tag g.night ∘ₗ LinearMap.proj x

def b (w h) : (∀ e, ((Q.y e).Γ (Q.wide w h)).L p) →ₗ[A.E.R] C.P.VQ :=
  LinearMap.pi fun e => (C.P.y e (Q.wide w h)).tag g.night ∘ₗ LinearMap.proj e

lemma read (x : C.P.VP) :
    x ∈ C.cable.read ↔ ∀ i, x i ∈ pile (C.P.log C.info i) :=
  peel_pi (C.P.log C.info) x

lemma obs (x : C.P.VQ) :
    x ∈ C.cable.obs ↔ ∀ i, x i ∈ pile (C.P.logY C.info i) :=
  peel_pi (C.P.logY C.info) x

variable {C} {reflection strict}
  (f : C.Tuned k reflection strict)

namespace Tuned

include f

lemma cover (d : Q.Dummy w) (a : Q.Hot w h)
    (x : C.P.VP) : ∃ z, C.a w h z - x ∈ C.cable.read := by
  choose z hz using fun i => f.floor.cover f.works d a i (x i)
  exact ⟨z,(C.read _).mpr hz⟩

lemma readDay (z) (hz : C.a w h z ∈ C.cable.read) (i) :
    (C.P.vm i (Q.wide w h)).tag g.night (z i) ∈ C.P.reflection i :=
  f.floor.to_day C.info i ((C.read _).mp hz i)

lemma diffDay {e} (re : reflection e) (z)
    (hz : C.a w h z - C.base e ∈ C.cable.read) (i) :
    (C.P.vm i (Q.wide w h)).tag g.night (z i) ∈ C.P.reflection i := by
  rw [← sub_add_cancel ((C.P.vm i (Q.wide w h)).tag g.night (z i)) (C.base e i)]
  exact add_mem (f.floor.to_day C.info i ((C.read _).mp hz i))
    (single_pile _ _ (f.daylight re i))


lemma exact_read (s : strict) (d : Q.Dummy w) (z) :
    C.a w h z ∈ C.cable.read ↔ ∀ x, ∃ y t,
      ((Q.vm x).up Q.wide_le_hot).Γ.L p y +
        ((Q.vm x).up Q.wide_le_stake).Γ.L p t = z x :=
  (C.read _).trans (forall_congr' (fun x =>
    f.floor.splits_vm f.works (f.strict_info s) f.air d x (z x)))

lemma move (d : Q.Dummy w)
    (i : Q.wide w h' ≤ Q.wide w h)
    (t : ok (Q.wide w h) (Q.wide w h'))
    (z : ∀ x, ((Q.vm x).Γ (Q.wide w h)).L p)
    (y : ∀ e, ((Q.y e).Γ (Q.wide w h')).L p)
    (hy : ∀ e : Edge Q.J, y e =
      ((Q.west e (Q.wide w h) (Q.wide w h')).comp (Q.right e _)).Γ.L p (z e.y) -
      ((Q.east e (Q.wide w h')).comp
        ((Q.left e _).comp ((Q.vm e.x).up i))).Γ.L p (z e.x)) :
    C.b w h' y = C.cable.d (C.a w h z) := by
  funext e
  change (C.P.y e _).tag _ (y e) = _
  have hd := Q.wide_here (h := h) g.infinity d.mem
  have hd' := Q.wide_here (h := h') g.infinity d.mem
  rw [hy e,map_sub,f.floor.tagWest e hd hd' t,f.floor.tagUpEast e hd hd']
  rfl

end Tuned
end Console
end Bench
end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
