module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Breeze.Rustle
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Nation
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Ping
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Hitch

/-!
# Ratchet winding preserves pairing
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX

open Function Studio Scale Studio.Fabric Studio.Fabric.Op

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [Stabilizers K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  [HasContact K]
variable {I : Batch} {E : Point}


variable {p : Panel K} {U P X : Hull E I K} {m : Dock U P X}
variable {D ι : Type} [Fintype D] [Fintype ι] {w : Wind ι}
variable {x y : ℕ} {G H : HS I K}
variable {π : I.Blocks} {S : Finset (Place ℚ)}
variable {d e r s b : HD I K} {t : Set (HD I K)}

section
omit [Stabilizers K] [SecondCountableTopology K] [HasContact K]

private theorem sum_stirs {J : Type} [Fintype J] {g : J → X.F.Op X.F t r} {f : I.Mix}
    (h : ∀ j, (g j).Stirs X.spin X.spin f) :
    (∑ j, g j).Stirs X.spin X.spin f := by
  intro d e de hd he v
  classical
  generalize (Finset.univ : Finset J) = u
  induction u using Finset.induction_on with
  | empty => simp
  | insert j u hj ih =>
    simp only [Finset.sum_insert hj, add_map, DC.Hom.add_f, LinearMap.add_apply, map_add]
    rw [ih, h j _ hd he]

variable {R : Type} [Ring R] {F : Fabric R (HD I K)}

/-- Fuse a generator with a detector. Parameters in the two *actual*
orientations. -/
def Roll.chirp (M : Roll F (D × ι)) (x y : ℕ) (G H : HS I K) (r s : HD I K)
    (g : F.Covers {seam x y G} t) (h : F.Covers {seam y x H} t)
    (l k : ι) : F.Op F t (r+s) :=
  ∑ a, mcomp (M.moveAt y x H s h) (M.moveAt x y G r g) (a,l) (a,k)

private theorem Roll.chirp_cut (M : Roll F (D × ι))
    (g : F.Covers {seam x y G} t) (h : F.Covers {seam y x H} t)
    {t'} (sub : t ⊆ t') (l k : ι) :
    (M.chirp x y G H r s g h l k).cut sub =
      M.chirp x y G H r s (g.trans (F.covers_subset sub)) (h.trans (F.covers_subset sub)) l k := by
  unfold chirp Op.cut
  rw [restrict_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← mrestrict_apply, mrestrict_mcomp _ _ _ (F.covers_subset sub),
    M.mrestrict_moveAt, M.mrestrict_moveAt]

end

/-- Access to an incident pair and the movement on each. Parameters
in the two actual orientations (therefore Hitch uses `turn H` there). -/
structure Rim (p : Panel K) (S : Finset (Place ℚ)) (π : I.Blocks)
    (x y : ℕ) (G H : HS I K) (r s b : HD I K) (t : Set (HD I K)) : Prop where
  gen : Envoy S x y G r
  det : Envoy S y x H s
  premium : 0 ≤ b
  hitch : Hitch π S p x y G (turn H) b
  laidG : Laid π.ν G
  laidH : Laid π.ν H
  laidR : Laid π.ν r
  laidS : Laid π.ν s
  inG : seam x y G ∈ t
  inH : seam y x H ∈ t
  spread : Spread π.ν t

/-- Matched winding laws. -/
structure Singing (p : Panel K) (S : Finset (Place ℚ)) (m : Dock U P X)
    (mp : Roll P.F (D × ι)) (mx : Roll X.F (D × ι)) (w : Wind ι) : Prop where
  nat : Nation p m
  breeze : Breeze S w
  ps : mp.Stirs S P.spin
  xs : mx.Stirs S X.spin
  pt : mp.Traverses S P.spin w
  xt : mx.Traverses S X.spin w

namespace Rim

variable (c : Rim p S π x y G H r s b t)
include c

theorem covG (X : Hull E I K) : X.F.Covers {seam x y G} t :=
  X.F.covers_subset (Set.singleton_subset_iff.mpr c.inG)

theorem covH (X : Hull E I K) : X.F.Covers {seam y x H} t :=
  X.F.covers_subset (Set.singleton_subset_iff.mpr c.inH)

theorem safe : SafeCuts (seam x y G) (seam y x H) := by
  have : SafeCuts (seam x y G) (seam x y (turn H)) :=
    .apart c.gen.ne c.gen.nonneg c.det.turn.nonneg c.gen.short c.det.turn.short c.hitch.1
  simpa using this

abbrev chirp (X : Hull E I K) (M : Roll X.F (D × ι)) :=
  M.chirp x y G H r s (c.covG X) (c.covH X)

private theorem stirs {M : Roll X.F (D × ι)} (st : M.Stirs S X.spin) {f : I.Mix}
    (g : Laid f G) (h : Laid f H) (r' : Laid f r) (s' : Laid f s) (l k) :
    (c.chirp X M l k).Stirs X.spin X.spin f := by
  apply sum_stirs; intro a
  rw [mcomp_apply]
  exact sum_stirs fun _ => (st.at_cut c.det h s' _ _ _).comp (st.at_cut c.gen g r' _ _ _) r'

private theorem touch {M : Roll X.F (D × ι)}
    (tr : M.Traverses S X.spin w) {F} (eq : turn F = H)
    {q : RowSeq I Nat.Primes} {j : RowSeq I ℕ} {h : HB I}
    (tick : Tick S q) (fw : Follows G F q j) (pos : 0 ≤ h) (rs : 0 ≤ r+s)
    (l k) (qp : Batch.QEntries (Roll.traceRow w q j l k)) :
    (c.chirp X M l k).cut (Set.subset_insert (mark x (HP.tagPrime q h)) t) =
      ((X.spin.single _ qp).cut (Set.empty_subset _)).pay rs := by
  subst H
  rw [chirp, M.chirp_cut]
  have z : Envoy S x y F s := by simpa using c.det.turn
  exact tr.traceAt c.gen z tick fw pos (X.F.covers_subset (layer ..))
    ((c.covG X).trans (X.F.covers_subset (Set.subset_insert ..)))
    ((show X.F.Covers {seam x y F} t by simpa using c.covH X).trans (X.F.covers_subset (Set.subset_insert ..)))
    rs l k qp

variable {mp : Roll P.F (D × ι)} {mx : Roll X.F (D × ι)}

theorem linkν (sing : Singing p S m mp mx w)
    (hd : Laid π.ν d) (he : Laid π.ν e)
    (paid : d+(r+s)+b ≤ e) (de : d+(r+s) ≤ e) (i : ℤ) (l k : ι) :
    m.Linked (c.chirp P mp l k) (c.chirp X mx l k) π.ν de i := by
  have rs := add_nonneg c.gen.fee_nonneg c.det.fee_nonneg
  obtain ⟨_,Q,_,⟨ch,q,j,h,tick,fw,pos,rfl⟩,g⟩ := c.hitch
  have eye : Dock.Eye (E := E) p.Use t π Q (HP.tagPrime q h) x b := by
    refine ⟨ch, fun F u => ?_, fun F u => ?_, c.premium,c.spread⟩
    · rw [← map_sub]; exact u.loom.covered x ch.apart
    · have sub : {seam x y G, seam x y (turn H)} ⊆ t := by
        rintro _ (rfl|rfl)
        · exact c.inG
        · simpa using c.inH
      exact ⟨(g u).nonneg, fun d => ((g u).le d).trans (F.covers_subset sub _)⟩
  intro v z pair
  exact eye.match_ν sing.nat.toRocks sing.nat.pTuned sing.nat.xTuned rs de paid hd he
    (c.laidR.add c.laidS)
    (c.stirs sing.ps c.laidG c.laidH c.laidR c.laidS l k)
    (c.stirs sing.xs c.laidG c.laidH c.laidR c.laidS l k)
    (sing.breeze.trace tick fw l k)
    (c.touch sing.pt (turn_turn H) tick fw pos rs l k _)
    (c.touch sing.xt (turn_turn H) tick fw pos rs l k _) pair

theorem link (sing : Singing p S m mp mx w)
    (hd : Laid π.ν d) (he : Laid π.ν e)
    (paid : d+(r+s)+b ≤ e) (de : d+(r+s) ≤ e) (i : ℤ) (l k : ι) :
    m.Linked (c.chirp P mp l k) (c.chirp X mx l k) I.e de i := by
  intro v z pair
  exact Dock.pair_e_of_ν sing.nat.toRocks π c.spread he
    ((c.stirs sing.ps .e .e .e .e l k).dots de i)
    ((c.stirs sing.xs .e .e .e .e l k).dots de i)
    (c.linkν sing hd he paid de i l k) pair

private theorem unit (X : Hull E I K) (M : Roll X.F MonoT) :
    c.chirp X M () () =
      (M.atom y x H s (c.covH X)).comp (M.atom x y G r (c.covG X)) := by
  let : Unique MonoT := ⟨⟨((),())⟩,fun _ => rfl⟩
  rw [chirp,Roll.chirp,Fintype.sum_unique,mcomp_apply,Fintype.sum_unique]
  rfl

theorem whistle {mp : Roll P.F MonoT} {mx : Roll X.F MonoT} {w : Wind Unit}
    (sing : Singing p S m mp mx w)
    (hd : Laid π.ν d) (he : Laid π.ν e)
    (paid : d+(r+s)+b ≤ e) (de : d+(r+s) ≤ e) (i : ℤ) :
    m.Linked
      ((mp.atom y x H s (c.covH P)).comp (mp.atom x y G r (c.covG P)))
      ((mx.atom y x H s (c.covH X)).comp (mx.atom x y G r (c.covG X)))
      I.e de i := by
  rw [← c.unit, ← c.unit]
  exact c.link sing hd he paid de i () ()

end Rim
end OAI.NumberTheory.Langlands.BlochKato.TP.CX
