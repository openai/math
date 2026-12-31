module

public import OAI.GroupTheory.Langlands.GC.Trace
public import OAI.GroupTheory.Langlands.GC.Moves
public import OAI.GroupTheory.Langlands.GC.KSeq.Quiet
public import OAI.GroupTheory.Langlands.GC.Spot

/-!
# Producing two-place Brauer symbols
-/

public section
noncomputable section

namespace OAI.GroupTheory.Langlands.GC

namespace Echo

open NumberTheory.Langlands

variable {p : ℕ} [hp : Fact p.Prime] {S : Finset (Place ℚ)} (F : Frame S p)

abbrev center (p : ℕ) [hp : Fact p.Prime] : FinPlace ℚ :=
  FinPlace.ratEquiv.symm ⟨p,hp.out⟩

set_option backward.isDefEq.respectTransparency.types false in
abbrev star (h : Ample p S) : S :=
  ⟨(center p).toPlace,h.fin _ (by simp [center])⟩

set_option backward.isDefEq.respectTransparency.types false in
theorem off {w : FinPlace ℚ} (ne : w.toPlace ≠ (center p).toPlace) : w.p.val ≠ p :=
  fun e ↦ ne (congrArg _ (FinPlace.p_injective (Subtype.ext (by simpa [center] using e))))

theorem fixed (h : Ample p S) {w : FinPlace ℚ} (ne : w.toPlace ≠ (center p).toPlace)
    (g) (hg : g ∈ AbsGal.inertia w.Comp) (x) :
    F.D.ρ (GS.loc S w g) x = x := by
  classical
  have a : Ample p (S.erase w.toPlace) := by
    refine ⟨fun v ↦ Finset.mem_erase.mpr ⟨fun e ↦ (by cases e),h.arch v⟩,
      fun v hv ↦ Finset.mem_erase.mpr ⟨?_, h.fin v hv⟩⟩
    intro e
    obtain rfl := Place.finite.inj e
    exact off ne hv
  exact (F.d.down_loc_act ..).trans ((GS.descends_iff ..).mp a.desc w
    (Finset.notMem_erase _ _) g hg x)

theorem pin (h : Ample p S) (v : S) (k : ℕ) :
    ∃ x : (F.D.tor (p^k)).H 1, ∀ u : Place ℚ, (F.D.tor _).resH (GS.loc S u) 1 x =
      ((Trace.seq F.d (dvd_refl (p^k))).res u.loc).κ (Pin.up u (Pin.point v.val)) := by
  have := F.dual.discrete
  let c := Trace.seq F.d (dvd_refl (p^k))
  obtain ⟨x,hx⟩ := (Out.inflates (F.D.tor (p^k)) (c.κ (Pin.point v.val))).mpr (fun w ↦ by
    rw [c.res_κ,h.unram (dvd_refl _) c]
    have ne : w.val.toPlace ≠ v.val := fun e ↦ w.prop (e.symm ▸ v.prop)
    have z := (Pin.quiet_finite _ _).mp (Pin.away _ _ ne)
    exact dvd_zero _ |>.trans (by rw [show 0 = ordInt _ from z.symm]))
  refine ⟨x,fun u ↦ ?_⟩
  rw [← (F.D.tor _).resH_comp (GS.pi S) u.loc.galMap,hx,c.res_κ]

abbrev localize {n : ℕ} (y : (cyclic (GS S) n).H 1) (v : Place ℚ) :
    (cyclic (AbsGal v.Comp) n).H 1 :=
  (cyclic (GS S) n).resH (GS.loc S v) 1 y

theorem test {n : ℕ} (y : (cyclic (GS S) n).H 1) (v : Place ℚ) (g) :
    hear g (localize y v) = hear (GS.loc S v g) y :=
  (cyclic (GS S) n).evalH1_res (GS.loc S v) g ((cyclicLine _ _).triv _) y

variable [CFT.LocalFormation]

theorem listen (h : Ample p S) (v : Place ℚ) (ne : v ≠ (center p).toPlace)
    [Nontrivial ((F.μ.res (GS.loc S v)).H 2)] :
    ∃ k, ∃ y : (cyclic (GS S) (p^k)).H 1, localize y v ≠ 0 ∧
      ∀ u, u ≠ (center p).toPlace → KSeq.Soft (p^k) u (localize y u) := by
  obtain ⟨g,x,m⟩ : ∃ g x, (roots v.Comp p).ρ (g ^ (p - 1)) x ≠ x := by
    cases v with
    | finite w => exact finite_moves (by rw [w.resChar_comp]; exact off ne)
    | infinite w =>
      exact arch_moves (M := F.μ.res (GS.loc S w))
        ((Trace.tor F.d).res w.loc)
  obtain ⟨x,rfl⟩ := (rootLocMap_bijective F.d v).surjective x
  obtain ⟨k,hk⟩ := Mu.primary x
  obtain ⟨y,hy,l⟩ := microphone F.dual (GS.loc S v g) x hk (by
    rw [← map_pow]
    intro e
    apply m
    rw [← (rootLocMap F.d v).comm]
    exact congrArg _ e)
  refine ⟨k,y,fun e ↦ hy (by rw [← test,e,map_zero]),fun u n ↦ ?_⟩
  cases u with
  | infinite => trivial
  | finite w => exact fun t ht ↦ (test ..).trans (l _ (fixed F h n t ht))

abbrev inv (v : S) : Spot.localH (GS.locs S) F.D v →+ QZ :=
  Trace.val F.d v.val

theorem peak (h : Ample p S) (v : S) (nv : v ≠ star h)
    [Nontrivial (Spot.localH (GS.locs S) F.μ v)] :
    Spot.Peak (GS.locs S) p (inv F) (star h) v := by
  have ne : v.val ≠ (center p).toPlace := fun e ↦ nv (Subtype.ext e)
  obtain ⟨k,y,hy,soft⟩ := listen F h v.val ne
  obtain ⟨x,hx⟩ := pin F h v k
  let n := p^k
  have := F.dual.discrete
  let A := F.D.tor n
  let c (u : Place ℚ) : KSeq n (A.res (GS.loc S u)) :=
    (Trace.seq F.d (dvd_refl (p^k))).res u.loc
  let i := F.D.torIncl n
  let e := (scalar (F.D.kills_tor n)).flip
  let eu (u : Place ℚ) : GMod.Pair (A.res (GS.loc S u)) (cyclic _ n) (A.res (GS.loc S u)) :=
    e.res _
  have he u (z) : (eu u).mul z 1 = z := scalar_one (F.D.kills_tor n) z
  have b : 1+1=2 := rfl
  let z := i.H 2 (e.cup b x y)
  have formula (u : S) :
      Spot.value (GS.locs S) (inv F) u z =
      (c u.val).val ((eu u.val).cup b ((c u.val).κ (Pin.up u.val (Pin.point v.val)))
        (localize y u.val)) := by
    change Trace.val _ _ (F.D.resH (GS.loc S u.val) _ (i.H 2 (e.cup b x y))) = _
    rw [GMod.resH_map,e.resH_cup,hx,Trace.val_tor _ (dvd_refl (p^k))]
    rfl
  refine ⟨k,z,?_,?_,fun u nu huv ↦ ?_⟩
  · rw [show z = i.H 2 (e.cup b x y) from rfl,← map_nsmul,(F.D.kills_tor (p^k)).H 2 _,map_zero]
  · intro hz
    have t := formula v
    rw [hz,map_zero] at t
    exact (c v.val).audible _ (he _) _ (soft _ ne) hy
      ((c v.val).val_injective (t.symm.trans (map_zero _).symm))
  · rw [formula,(c u.val).quiet _ (he _) _ (soft _ (fun h ↦ nu (Subtype.ext h))) _
      (Pin.away _ _ (fun h ↦ huv (Subtype.ext h))),map_zero]

end Echo

end OAI.GroupTheory.Langlands.GC
