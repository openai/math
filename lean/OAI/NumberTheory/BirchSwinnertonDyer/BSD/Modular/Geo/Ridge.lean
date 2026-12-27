module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.LaurIndep

/-!
# Residue coordinates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open LaurentSeries

variable {q : Nat.Primes}

namespace ProbeField

abbrev Crest (q : Nat.Primes) := Res (ProbeField q)

abbrev Surf (q : Nat.Primes) := (kq q)⸨X⸩

abbrev Shore (q : Nat.Primes) := LS.base (kq q)

/-- Boundary residue embedding. -/
def wash : Surf q →ₐ[kq q] Crest q :=
  (Res.mapAlg boundary norm_boundary).comp DiskFrac.resLaur.symm.toAlgHom

lemma wash_red (x : DiskFrac q) :
    wash (DiskFrac.resLaur (red x)) = red (boundary x) := by
  change Res.mapAlg _ _ (DiskFrac.resLaur.symm _) = _
  rw [AlgEquiv.symm_apply_apply,Res.mapAlg_red]

def tide : DiskPos q →ₐ[ballCp q] ProbeField q :=
  (boundary.restrictScalars _).comp (IsScalarTower.toAlgHom _ _ _)

lemma red_tide (x : DiskPos q) :
    Red (tide x) (wash (toLaurent _ (DiskPos.side x))) :=
  (DiskFrac.resLaur_red x).mapAlg boundary norm_boundary

lemma tide_mem (x : DiskPos q) : tide x ∈ E q := memE _

lemma tide_X : tide DiskPos.X = z q :=
  congrArg boundary (DiskFrac.pos_X q)

lemma wash_slot : wash (LS.slot (kq q)) = red (z q) := by
  simpa only [LS.slot,DiskPos.side_X,tide_X] using
    (red_tide (q := q) DiskPos.X).eq.symm

lemma wash_exists {x : ProbeField q} (hx : x ∈ B q) :
    ∃ a, wash a = red x := by
  by_cases h : ‖x‖ ≤ 1
  · obtain ⟨_,⟨y,rfl⟩,e⟩ := closure_approx (E q) hx one_pos
    exact ⟨_,(wash_red y).trans ((red_self h).congr e).eq⟩
  · exact ⟨0,(map_zero _).trans (red_out h).symm⟩

lemma Runs.red_E {σ : Gq q} (hi : σ ∈ Iq q) {h : Move q} (hh : Runs σ h)
    {x : ProbeField q} (hx : x ∈ E q) : red (h x) = red x := by
  obtain ⟨x,rfl⟩ := hx
  change red (h (boundary x)) = red (boundary x)
  rw [hh x,← wash_red,DiskFrac.red_Iq hi,wash_red]

def coastal : Subfield (Crest q) := (Shore q).map wash.toRingHom

lemma coastal_const (a : kq q) : algebraMap _ (Crest q) a ∈ coastal :=
  ⟨_,line.const _ _,wash.commutes a⟩

lemma coastal_slot : red (z q) ∈ coastal :=
  ⟨_,line.self _ _,wash_slot⟩

end ProbeField

open ProbeField

namespace Spot

def knob : Spot q → Surf q
  | none => (LS.slot (kq q))⁻¹
  | some a => algebraMap _ _ a + LS.slot (kq q)

lemma knob_mem (i : Spot q) : i.knob ∈ Shore q := by
  cases i
  · exact inv_mem (line.self _ _)
  · exact add_mem (line.const _ _) (line.self _ _)

lemma wash_knob (i : Spot q) : wash i.knob = red i.edgeBase := by
  have e := (fresh_z q).norm
  cases i with
  | none =>
    rw [knob,map_inv₀,wash_slot]
    exact ((red_self e.le).inv (red_ne.mpr e)).eq.symm
  | some a =>
    rw [knob,map_add,wash.commutes,wash_slot]
    exact (((teich_red a).map_alg _).add (red_self e.le)).eq.symm

lemma coastal_edge (i : Spot q) : red i.edgeBase ∈ coastal :=
  ⟨_,i.knob_mem,i.wash_knob⟩

open PowerSeries in
lemma choose_knob {x : Surf q} (hx : Transcendental (kq q) x) :
    ∃ (i : Spot q) (f : Surf q →ₐ[kq q] Surf q), f i.knob = x := by
  rcases LS.dichotomy x with ⟨y,e⟩ | ⟨y,e,h⟩
  · let b := constantCoeff y
    have en : y - C b ≠ 0 := sub_ne_zero.mpr fun g =>
      trans_iff.mp hx b (by rw [← e,g,LS.map_C])
    obtain ⟨f,hf⟩ := LS.subst _ (by simp [b]) en
    exact ⟨some b,f,by rw [knob,map_add,f.commutes,LS.slot,hf,map_sub,LS.map_C,
      add_sub_cancel,e]⟩
  · have en : y ≠ 0 := by
      have hn := inv_ne_zero (show x ≠ 0 by simpa using trans_iff.mp hx 0)
      rintro rfl
      exact hn (e.symm.trans (map_zero _))
    obtain ⟨f,hf⟩ := LS.subst _ h en
    exact ⟨none,f,by rw [knob,map_inv₀,LS.slot,hf,e,inv_inv]⟩

lemma through (j : Surf q →ₐ[kq q] Crest q) {a : Crest q}
    (ha : Transcendental (kq q) a) (ra : a ∈ Set.range j) :
    ∃ (i : Spot q) (β : Crest q ≃ₐ[kq q] Crest q),
      β (red i.edgeBase) = a ∧ ∀ z, β (wash z) ∈ Set.range j := by
  obtain ⟨x,rfl⟩ := ra
  have hx : Transcendental (kq q) x :=
    trans_iff.mpr fun b e => trans_iff.mp ha b (by rw [e,j.commutes])
  obtain ⟨i,f,hf⟩ := choose_knob hx
  obtain ⟨σ,hσ⟩ := Ambient.move (modest_kq q).laur wash.toRingHom (j.comp f).toRingHom
  change ∀ z, σ (wash z) = j (f z) at hσ
  let β : Crest q ≃ₐ[kq q] Crest q :=
    { σ with
      commutes' := fun y => by
        change σ _ = _
        simpa only [AlgHom.commutes] using hσ (algebraMap _ _ y) }
  refine ⟨i,β,?_,fun z => ⟨_,(hσ z).symm⟩⟩
  change σ _ = _
  rw [← wash_knob,hσ,hf]

end Spot
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
