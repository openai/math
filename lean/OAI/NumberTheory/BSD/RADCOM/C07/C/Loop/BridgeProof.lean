module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Loop.BridgeTask
public import OAI.NumberTheory.BSD.RADCOM.C07.D.Local
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Cross
import OAI.NumberTheory.BSD.RADCOM.C03.SpecArrow.Basic
import OAI.NumberTheory.BSD.RADCOM.EC.Local.FrobSector
import OAI.NumberTheory.BSD.RADCOM.EC.Local.GalCongr
import OAI.NumberTheory.BSD.RADCOM.Cat.ImageAdd

/-!
# Bridge functoriality and packet compatibility

Fix a packet point. Sector away the change of label by Frobenius,
so the two crossings act by mutually inverse relabelings.
-/

namespace OAI.NumberTheory.BSD.RADCOM.PhaseRF

open Sheet Arr OAI.NumberTheory.RankCircuits

variable {W : Coh}

attribute [local wt] Coh.project_src Coh.project_tgt

section
variable [W.Zonal]

/-- To test an inclusion, project separately to each sector. -/
private theorem map_le_of_sector {r : RP} {A} (hA : (W.place r).Local A) {f : W.C.Arr}
    (hf : f.src = A) (K : NF) {X Y}
    (hs : ∀ s : Sector K r, (f ⊚ W.project s.zone A).map X ≤ Y) :
    f.map X ≤ Y := by
  classical
  have all (t : Finset (Sector K r)) : (f ⊚ W.project (t.sup AV.zone) A).map X ≤ Y := by
    induction t using Finset.induction with
    | empty =>
      rwₒ [Finset.sup_empty, W.project_bot hA, comp_zero]
      simp
    | @insert s t h ih =>
      have hd : Disjoint s.zone (t.sup AV.zone) :=
        Finset.disjoint_sup_right.mpr fun j hj => AV.zone_disjoint
          (fun he : s = j => h (he.symm ▸ hj))
      rwₒ [Finset.sup_insert, W.project_sup hA hd, comp_add]
      exact (map_add_le ..).trans (sup_le (hs s) ih)
  specialize all Finset.univ
  rwₒ [AV.sup_zone, W.project_top hA, comp_id] at all
  exact all

/-- Split a projection across a crossing-bridge. -/
private theorem sandwich {r : RP} {A B}
    (ha : (W.place r).Local A) (hb : (W.place r).Local B)
    {f g m : W.C.Arr} (hf : f :ₒ A ⟶ B) (hm : m :ₒ B ⟶ B)
    {X Y Z} {S : Zone r}
    (h1 : (f ⊚ W.project S A).map X ≤ Y) (h2 : m.map Y ≤ Y)
    (h3 : (g ⊚ W.project S B).map Y ≤ Z) :
    ((g ⊚ m ⊚ f) ⊚ W.project S A).map X ≤ Z := by
  have eq : (g ⊚ m ⊚ f) ⊚ W.project S A =
      (g ⊚ W.project S B) ⊚ m ⊚ (f ⊚ W.project S A) := by
    rw [comp_assoc g (W.project S B), ← comp_assoc m f,
      ← comp_assoc (W.project S B), W.project_natural S ha hb (hm.comp hf)]
    simp only [comp_assoc, W.project_idem ha]
  rwₒ [eq, map_comp, map_comp (g := m)]
  exact le_trans ((map_mono _ ((map_mono _ h1).trans h2))) h3

end

private theorem frob {p : Nat.Primes} {E : Curve} (he : E.Good p) (g : E.dyadic) :
    ∃ K : NF, ∀ s : Sector K p, ∃ g' : E.dyadic,
      s.zone.Sends (-1) g g' ∧ s.zone.Sends 1 g' g := by
  obtain ⟨K,h⟩ := E.exists_frob_sector he g.property
  refine ⟨K, ?_⟩
  intro s
  let g' : E.dyadic := ⟨E.gal (s.lift.frob ^ (-1 : ℤ)) g,
    by simpa only [Curve.gal_dyadic] using g.property⟩
  have h' : s.zone.Sends (-1) g g' :=
    fun v hv => h v s.lift (by rw [AV.mem_zone.mp hv, s.restr_lift]) _
  refine ⟨g', h', ?_⟩
  intro v hv
  rw [← h' v hv, zpow_one, zpow_neg, zpow_one]
  exact E.gal_gal_inv ..

private theorem cross_res_square [W.Here] {P : GoodSet} {F : W.C.RF} (h : F.WeakRF P)
    {p} (hp : p ∈ P) {d} (hd : 0 ≤ d) {A B C D : Box}
    (x : Box.Cross p d B A) (y : Box.Cross p d D C) (hbd : B ≤ D) (hac : A ≤ C) (w) :
    F.cross p d B A w ⊚ (W.place p).redArr d (F.res D B w) =
      (W.place p).redArr d (F.res C A w) ⊚ F.cross p d D C w := by
  rw [← h.cross_of_le hp hd hbd, ← h.cross_of_le hp hd hac,
    h.cross_comp hp hd x (.of_le hbd), h.cross_comp hp hd (.of_le hac) y]

public theorem bridgeTheory [LocalTheory] : BridgeTheory where
  natural {W} _ {P G F H f} hf hh h {p d} hp hd B w {n} hn := by
    unfold bridge
    rw [comp_assoc, comp_assoc,
      ← hf.rf.cross_nat hp hd (B.cross_early ..) hh.rf h.fam,
      ← comp_assoc (loc ..), (hf.local hp hd).hom hh h _ w hn,
      comp_assoc, ← comp_assoc, ← hf.rf.cross_nat hp hd (B.cross_mid ..) hh.rf h.fam,
      comp_assoc]
  res {W} _ {P G F} hf {p d} hp hd {A B} h w {n} hn := by
    unfold bridge
    rw [comp_assoc, comp_assoc,
      cross_res_square hf.rf hp hd (A.cross_early ..) (B.cross_early ..)
        (Box.early_mono h le_rfl) (Box.mid_mono h le_rfl),
      ← comp_assoc (loc ..), (hf.local hp hd).res _ _ _ hn, comp_assoc, ← comp_assoc,
      cross_res_square hf.rf hp hd (A.cross_mid ..) (B.cross_mid ..)
        (Box.mid_mono h le_rfl) h, comp_assoc]
  packet {W} _ {P G F} hf {p d} hp hd {E} he {a σ} hs B w {n} hn g b hm := by
    obtain ⟨K,hK⟩ := frob he g
    apply map_le_of_sector (r := p) ((W.place p).local_red hd _) (F.bridge_on ..).src K
    intro s
    obtain ⟨g',h1,h3⟩ := hK s
    unfold bridge
    refine sandwich ((W.place p).local_red hd _) ((W.place p).local_red hd _)
      (F.fam.cross_on ..) (F.loc_on ..)
      (hs.map_cross hp hd (B.aligned_early ..) (by simp [Band.translate_translate]) h1 w b) ?_
      (hs.map_cross hp hd (B.aligned_mid ..) (by simp) h3 w b)
    have hx := ((hs.fan (B.mid p d) w).mem g' b).2
    exact (hf.specializes hp hd _ _ hn).map_spec (W.extended _) hx hx (hm _ _)

end OAI.NumberTheory.BSD.RADCOM.PhaseRF
