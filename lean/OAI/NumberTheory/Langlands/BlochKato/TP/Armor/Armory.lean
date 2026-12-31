module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.A2Law
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Fort
public import OAI.NumberTheory.Langlands.PlacesContactSum
import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Turn
import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Gird.Glide
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Fly
import OAI.NumberTheory.Langlands.BlochKato.TP.MigrationStir

/-!
# Gambit assembly
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Armor

open Studio

open Scale Filter CX Fabric

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K]
variable {I : Batch} {S : Stage K} {p : ℕ} [Fact p.Prime]
    {T : Zoom S.E} {D : Finset (Place ℚ)}


abbrev spool (T : Zoom S.E) (I : Batch) (p : ℕ) [Fact p.Prime] :=
  T.fleetSpin I (pairCell S p)

section
variable {J : Type} {ρ : AbsGal ℚ → Matrix J J ℤ_[p]}
variable {x y : ℕ} {E : HS I K} {r : HD I K}

lemma brush_map {n : ℕ} {e e' : Seam K} {r r' : Paint K}
    {j k : J} {a b : Paint K} {h : a+r ≤ b} {h' : a+r' ≤ b}
    (he : e = e') (hr : r = r') :
    HEq ((brush S ρ n x y e r j k).map h) ((brush S ρ n x y e' r' j k).map h') := by
  cases he
  cases hr
  rfl

/-- Along precisely the rows between which f moves, seam and fee
are unchanged, so our row choices match. -/
lemma stirs (he : 0 ≤ E) (f : I.Mix) (h : Laid f E) (k : Laid f r) (j l : J) :
    ((fly T ρ).move x y E r j l).Stirs (spool T I p) (spool T I p) f := by
  refine (fly_inks T ρ x y he (draw E) (draw r) j l).stirs f ?_
  intro _
  filter_upwards [((draw E).laid f).mp h, ((draw r).laid f).mp k]
    with n h k i j hf _ _ _ _ _
  exact brush_map (h i j hf) (k i j hf)

variable [Fintype J] [DecidableEq J]

lemma calm (hw : Gird S ρ D)
    {r' : RowSeq I (Paint K)} {hr : Draw r r'}
    {w w'} (a : Etch (p:=p) T Cart.empty hr w w') :
    (fly T ρ).Calm D w := by
  intro x y E s h j k
  exact hw.commutes T
    (a.cleave (cart_edge x y h.nonneg (draw E))
      (covers_subset _ (Set.empty_subset _))
      (fun _ _ => covers_subset _ (Set.empty_subset _)))
    h j k

variable [SecondCountableTopology K] [Stabilizers K] [HasContact K]

lemma league (rd : S.Ready) (hw : Gird S ρ D) :
    (fly T ρ).League D (spool T I p) where
  glides := hw.glides T
  stirs := by intro _ _ _ _ h f; exact stirs h.nonneg f
  triangle f g h := hw.triangle T rd f.ne g.ne h.ne f.nonneg g.nonneg h.nonneg
    f.short g.short h.short

end

lemma slides : Slides T (spool T I p) := by
  intro z hz d e d' e' hd he h x
  have v := T.zoom_act_diag I (pairCell S p) Cart.empty he z hz
  rw [Spin.act_single, Op.cut, Op.restrict_refl] at v
  have u := Etch.id T p (Cart.empty (I:=I))
  let y := ((Op.id (Hull T I p) ∅).map h).f x
  let w := (spool T I p).single z hz
  have hy : (w.map h).f x = (w.diag e).f y :=
    (w.pre_apply ((add_zero _).symm.le.trans h) (add_zero e).le x).symm
  rw [hy]
  filter_upwards [u hd he h x, v y] with ω a b i k
  rw [b i, a i k, Op.zsmul_map, DC.Hom.zsmul_f, DC.Hom.zsmul_f]
  simp only [LinearMap.smul_apply, DC.Hom.one_f, LinearMap.id_apply]

section
variable {L J : Type} [Fintype L] [DecidableEq L] [Fintype J] [DecidableEq J]
    {R : Rotor K p (L × J)} {W : Wind J}

lemma turns (hw : Gird S R.P D) (h : Chime R W D) :
    (fly T R.P).Turns D (spool T I p) W where
  trace {x y E F r s q j d} hf hg hq ht h0 cf cg nn a b qp := by
    have hc : Cart (Roll.traceCut x y E F q d) _ := .drop
      (((Set.finite_singleton _).insert _).insert _) (by
        rintro _ (rfl|rfl|rfl)
        · exact mark_nonneg.mpr (HP.tagPrime_nonneg q h0)
        · exact seam_nonneg hf.nonneg
        · exact seam_nonneg hg.nonneg)
    exact hw.trace h slides hc hq (.inl rfl) hf hg.turn ht
      (.inr (.inl rfl)) (by rw [seam_turn]; exact .inr (.inr rfl))
      a b nn cf cg qp
  recur {x y E r c q d} hf hq ht h0 cf a b hd hh := by
    have hc : Cart (Roll.recurCut x y E q d) _ := .drop
      ((Set.finite_range _).insert _) (by
        rintro _ (rfl|⟨i,rfl⟩)
        · exact mark_nonneg.mpr (HP.tagPrime_nonneg q h0)
        · exact seam_nonneg (hf i).nonneg)
    exact hw.recur h slides hc hq (.inl rfl) hf
      (fun i => .inr ⟨i,rfl⟩) ht a b cf hd hh

end

variable [SecondCountableTopology K] [Stabilizers K] [HasContact K]

section

variable {L J : Type} [Fintype L] [DecidableEq L] [Fintype J] [DecidableEq J]
    {R : Rotor K p (L × J)} {W : Wind J}
    {A : Rotor K p MonoT} {W' : Wind Unit} {V : Rotor K p (L × J)}

public theorem packetA2 [LocalContactSum] (rd : S.Ready) (fort : Fort S) (hs : Safe p D)
    (hm : ∀ g j k, V.P g j k = A.P g⁻¹ ((),()) ((),()) * R.P g j k)
    (sr : Sound R.P D) (st : Sound A.P D) (sv : Sound V.P D)
    (cr : Chime R W D) (ct : Chime A W' D) :
    A2 (I:=I) D R A V W W' ⟨fly T R.P, fly T A.P, fly T V.P⟩ := by
  have r := gird fort hs sr
  have t := gird fort hs st
  have v := gird fort hs sv
  refine {
    archive_r := r.archive T
    archive_t := t.archive T
    archive_v := v.archive T
    calm h := ⟨calm r h, calm t h, calm v h⟩
    right := ?_
  }
  exact {
    league_r := league rd r
    league_t := league rd t
    glides_v := v.glides T
    stirs_v := by intro _ _ _ _ h f; exact stirs h.nonneg f
    turns_r := turns r cr
    trace_t := (turns t ct).toTraverses
    pass := r.pass T t
    pass_self := t.pass T t
    factors := r.factors T t v hm
  }

end

public theorem armory [LocalContactSum] (rd : S.Ready) (fort : Fort S) :
    Armory S := by
  intro p _ T I D hs L J _ _ _ _ R W A W' V hm sr st sv cr ct
  exact ⟨_, packetA2 rd fort hs hm sr st sv cr ct⟩
