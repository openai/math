module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Nebula

/-!
# A cocycle criterion, for crystalline descent

For a crystalline representation we ask for comparison at
leg 1 in one fixed frame. The criterion can be pushed to
arbitrary rings and gives cocycle on universal bands.
It also identifies the Galois action by specialization to a
graph.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open Common Hodge Disk Module Filter Function
open scoped Topology

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι] {X : LocalRep p ι}
  {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

namespace MatRep.Desk
open AInf

variable (A : X.Desk)

def chime (s : X.Seed) : Matrix ι ι (BDRPlus p) :=
  A.gauge s _ ((Cut.least p 2).leg (i := 1) (by rw [Cut.j_least]; decide)) (logLeg p 1)

abbrev foot (s : X.Seed) : MIso ι ι (BDR p) :=
  (s.spiral (-1)).P.map (algebraMap _ _)

lemma foot_gauge (s : X.Seed) (c : Cut p) (hi : 1 < c.j) :
    (foot s).val * (A.gauge s c (c.leg hi) (logLeg p 1)).map (incPlus p) =
      (A.B.map (Mer.eval p 1)).val := by
  rw [foot, ← s.clouds_leg c hi, map_gauge, ← c.eval_plus hi, clouds_gauge, Cut.eval_mer]

lemma foot_chime (s : X.Seed) :
    (foot s).val * (A.chime s).map (incPlus p) = (A.B.map (Mer.eval p 1)).val :=
  A.foot_gauge ..

lemma chime_pad (cr : X.IsCris) (s : X.Seed) (c : Cut p) (hi : 1 < c.j) :
    A.chime s = (A.pad s c).map (c.leg hi) := by
  rw [← gauge_zero, ← A.gauge_cris _ _ cr _ (logLeg p 1)]
  exact Matrix.map_injective (BDRPlus.inj p)
    ((foot s).val_mul_cancel ((A.foot_chime s).trans (A.foot_gauge s c hi).symm))

/-- Universal property for crystalline transport. -/
structure Song (x y : AInf p →+* R) (M : Matrix ι ι R) : Prop where
  assoc : Associated (x (xi p 1)) (y (xi p 1))
  leg {S : Type} [CommRing S] (f : R →+* S) (hn : IsNilpotent (f (x (xi p 1))))
      (a b : BDRPlus p →+* S)
      (hx : a.comp (legPlus p 1) = f.comp x)
      (hy : b.comp (legPlus p 1) = f.comp y)
      (s : X.Seed) :
    (A.chime s).map a * M.map f = (A.chime s).map b

lemma song_refl (x : AInf p →+* R) : A.Song x x 1 where
  assoc := .refl _
  leg f hn a b hx hy s := by
    have : a = b := legPlus_ext 1 (RingHom.congr_fun (hx.trans hy.symm)) (by
      rw [← RingHom.comp_apply, hx]; exact hn)
    rw [this, Matrix.map_one f (map_zero f) (map_one f), Matrix.mul_one]

namespace Song
variable {A} {x y z : AInf p →+* R} {M N : Matrix ι ι R} (h : A.Song x y M)
include h

lemma map (j : R →+* S) : A.Song (j.comp x) (j.comp y) (M.map j) where
  assoc := h.assoc.map j
  leg f hn a b hx hy s := h.leg (f.comp j) hn a b hx hy s

lemma trans (k : A.Song y z N) : A.Song x z (M*N) where
  assoc := h.assoc.trans k.assoc
  leg {S} _ f hn a c hx hz s := by
    have n : IsNilpotent (f (y (xi p 1))) :=
      (nilradical S).mem_of_dvd (map_dvd f h.assoc.dvd) hn
    have pS := map_unit_nat (bdrUnit p) a
    let b := jetEval 1 (f.comp y) pS n
    have hy : b.comp (legPlus p 1) = f.comp y := RingHom.ext (jetEval_legPlus _ _ _ _)
    rw [Matrix.map_mul, ← Matrix.mul_assoc, h.leg f hn a b hx hy s, k.leg f n b c hy hz s]

end Song

variable (cr : X.IsCris) (u : Band p R) (hd : u.d = 1)
include cr hd
variable {M N : Matrix ι ι R}

section
variable (c : Cut p) (hi : 1 < c.j) (a : u.Access c)
include hi

omit hd in
lemma map_chime (s : X.Seed) (o : Dir) (f : u.D c →+* S) {x y : BDRPlus p →+* S}
    (t : u.Twin 1 (f.comp (u.of c)) x y) :
    ((A.pad s c).map (a.pull o)).map f = (A.chime s).map ⇑(o.dest x y) := by
  rw [A.chime_pad cr s c hi, map_chain, map_chain, a.leg_pull o hi f t]

lemma pad_song (h : A.Song u.x u.y M) (s : X.Seed) :
    (A.pad s c).map (a.pull .toX) * M.map (u.of c) =
      (A.pad s c).map (a.pull .toY) := by
  have lift {P Q : Matrix ι ι (u.D c)} (H :
      ∀ {S : Type} [CommRing S] (f : u.D c →+* S) {x y : BDRPlus p →+* S},
      u.Twin 1 (f.comp (u.of c)) x y → P.map f = Q.map f) : P = Q := by
    refine Matrix.ext fun i j => u.detect c hd.le hi ?_
    intro _ _ f _ _ t
    exact congrArg (· i j) (H f t)
  apply lift
  intro _ _ f x y t
  rw [Matrix.map_mul, A.map_chime cr u c hi a _ _ f t, A.map_chime cr u c hi a _ _ f t]
  exact h.leg (f.comp (u.of c)) (t.nil .toX) x y (RingHom.ext (t.leg .toX)) (RingHom.ext (t.leg .toY)) s

lemma of_pad_song (h : ∀ s,
    (A.pad s c).map (a.pull .toX) * M.map (u.of c) =
      (A.pad s c).map (a.pull .toY)) :
    A.Song u.x u.y M where
  assoc := u.link 1 hd.le
  leg {S} _ f hn x y hx hy s := by
    have v := u.visible_xi c hi
    obtain ⟨f,rfl⟩ := v.thick.exists_extend v.reg f (map_unit_nat (bdrUnit p) x) hn
    have t : u.Twin 1 (f.comp (u.of c)) x y := by
      constructor
      · intro o
        cases o
        · exact RingHom.congr_fun hx
        · exact RingHom.congr_fun hy
      · exact fun o => (nilradical S).mem_of_dvd (map_dvd _ (u.link_face o hd.le).dvd) hn
    have e := congrArg (fun P => P.map f) (h s)
    rw [Matrix.map_mul, A.map_chime cr u c hi a _ _ f t, A.map_chime cr u c hi a _ _ f t] at e
    exact e
end

variable (hi : A.i = 1)
include hi

lemma song_unique (h : A.Song u.x u.y M) (k : A.Song u.x u.y N) : M = N := by
  have l : 1 < (u.stage 0).j := hd ▸ u.d_lt 0
  obtain ⟨s⟩ := A.frame.isDR.exists_seed
  have d := (A.den_pad s (u.stage 0)).map ((u.access 0).pull .toX)
  rw [Band.Access.pull_of] at d
  exact Matrix.map_injective (u.inj _) (d.cancel (u.reg_den A .toX _ ((hd.trans hi.symm).le))
    ((A.pad_song cr u hd _ l (u.access _) h s).trans (A.pad_song cr u hd _ l (u.access _) k s).symm))

lemma exists_song (cov : u.Covered Set.univ) :
    ∃ M, A.Song u.x u.y M := by
  let d : X.Duet u := ⟨u.allLabels cov, u.noShift, .inl cr⟩
  let pair (s : X.Seed) : d.Match := ⟨fun _ => s, fun g _ => s.move_cris cr g⟩
  obtain ⟨s⟩ := A.frame.isDR.exists_seed
  let e : d.Scene := ⟨.toX, A, A, le_rfl, (hd.trans hi.symm).le, ⟨pair s⟩⟩
  obtain ⟨M,h,_⟩ := e.solve (w := 1) (.inl cr)
  refine ⟨M, A.of_pad_song cr u hd (u.stage 0) (hd ▸ u.d_lt 0) (u.access _) (fun s => ?_)⟩
  apply Matrix.map_injective (u.punct_inj _)
  dsimp only
  rw [Matrix.map_mul]
  have panel := h.panel (u.access 0) (pair s)
  rw [map_one, one_smul, Duet.Match.panel, Duet.Match.panel,
    gauge_cris _ _ _ cr, gauge_zero, gauge_cris _ _ _ cr, gauge_zero] at panel
  exact panel

/-! ## Graphs -/

omit hi hd
variable (g : Gp p)

lemma gal_foot (s : X.Seed) :
    ((X.actIso g).map (algebraMap _ (BDR p))) * (foot s).map (galt g) =
      foot s := by
  have eq := congrArg (fun M => M.map (algebraMap _ (BDR p))) (((s.spiral (-1)).cris cr).1 g)
  have gall : (algebraMap _ (BDR p)).comp (galST g) =
      (galt g).comp (algebraMap _ _) := RingHom.ext (fun a => algebraMap.smul' g a (BDR p))
  rw [moveST, MIso.map_mul, MIso.map_map, MIso.map_map, ← IsScalarTower.algebraMap_eq, gall] at eq
  exact eq

omit cr

abbrev galA := MulSemiringAction.toRingHom _ (AInf p) g
abbrev galJet := MulSemiringAction.toRingHom _ (BDRPlus p) g

lemma graph_chime {P : Matrix ι ι (AInf p)}
    (h : A.Song (RingHom.id _) (galA g) P) (s : X.Seed) :
    A.chime s * P.map (legPlus p 1) = (A.chime s).map (galJet g) := by
  let m := IsLocalRing.maximalIdeal (BDRPlus p)
  refine Matrix.ext fun i j => congrFun (IsHausdorff.funext' m ?_) j
  intro n k
  let f := Ideal.Quotient.mk (m^n)
  have hn : IsNilpotent (f (legPlus p 1 (xi p 1))) := by
    refine ⟨n, ?_⟩
    rw [← map_pow, legPlus_xi]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow (show _ ∈ IsLocalRing.maximalIdeal (BDRPlus p) from
      (BDRPlus.span_xi p) ▸ Ideal.mem_span_singleton_self _) _)
  have hy : (f.comp (galJet g)).comp (legPlus p 1) = (f.comp (legPlus p 1)).comp (galA g) :=
    RingHom.ext fun a => congrArg f (legPlus_smul p 1 g a).symm
  have e := h.leg (f.comp (legPlus p 1)) hn f (f.comp (galJet g)) rfl hy s
  rw [← map_chain, ← Matrix.map_mul] at e
  exact congrArg (· i k) e

include cr

lemma graph_song {P : Matrix ι ι (AInf p)}
    (h : A.Song (RingHom.id _) (galA g) P) :
    A.B.val * P.map (Mer.of p) =
      ((X.actIso g).map (algebraMap _ (Mer p))).val * (A.B.map (Mer.gal g)).val := by
  obtain ⟨s⟩ := A.frame.isDR.exists_seed
  apply Matrix.map_injective (Mer.eval_injective p 1)
  dsimp only
  have ev : (Mer.eval p 1).comp (Mer.of p) = (incPlus p).comp (legPlus p 1) :=
    RingHom.ext (Mer.eval_of p 1)
  have ga : (incPlus p).comp (galJet g) = (galt g).comp (incPlus p) :=
    RingHom.ext fun a => BDRPlus.algebraMap_smul ..
  have int : (Mer.eval p 1).comp (algebraMap ℤ_[p] _) = algebraMap _ _ :=
    RingHom.ext (Mer.eval_algebraMap p 1)
  rw [Matrix.map_mul, map_chain, ev, ← MIso.val_map, ← A.foot_chime s, ← map_chain,
    Matrix.mul_assoc, ← Matrix.map_mul, A.graph_chime g h, map_chain, ga,
    ← gal_foot cr g s, MIso.val_mul, Matrix.mul_assoc, ← map_chain,
    MIso.val_map (foot s), ← Matrix.map_mul, foot_chime, Matrix.map_mul]
  simp only [MIso.val_map, map_chain, int, Mer.eval_comp_gal]

end MatRep.Desk
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
