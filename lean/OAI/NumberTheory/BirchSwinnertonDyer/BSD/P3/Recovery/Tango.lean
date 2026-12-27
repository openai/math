module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Cheap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Yard
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Slopes
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Optics
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Notch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Prism

/-!
# Propagation and recombination
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery

open Stars Raw P2 P4 _root_.CategoryTheory CategoryTheory Limits SharedCat FM

open scoped NNReal
variable {C : Context} {B : Block C} {D E : Sheet C} {F : Level} {M : FAb} {v : Place ℚ}

section Back

open Wide Cabin Rx

open Common
variable {a : Wheel C (.laur v)} {i s t : ℝ}

private lemma absorb (p : Beam D E i (⊤ : Zones v) t)
    (hi : a.val.Leaf i) (hs : 0 ≤ s)
    (g : Guards (ofSeam (a.val.spoke i).profile.transpose)
      (ofX (s • Pole.atBase v)) (t • Pole.atBase v))
    {x : Val D a M} (hx : Deep (-s) x) :
    Deep 0 (grow p.le x) := by
  rw [Deep,grow,move_app, ← asP_pull]
  refine asP_le.mpr (Band.Hom.mapL_depth _ ?_) hx
  have strict := (p.pass a.valid).strict rfl M v
  rw [← Band.Hom.app_eq_zero _ (strict.refl (-s)) (strict.refl 0)]
  obtain ⟨b,h⟩ := (eventually_covers D a.valid).exists
  have mem := h.fits hi.1
  rw [← cancel_epi (h.tape M v (-s) 0).hom,
    h.tape_shift (p.covers h mem) M v p.le le_rfl (b.reads_same M p.le rfl v le_rfl le_rfl),
    comp_zero]
  refine (congrArg (· ≫ _) ?_).trans zero_comp
  have cost : costPin (back a.val i).val (mark v (0 - -s)).val (part v ⊤ t).val := by
    apply cost_back _ (mark_pin _ _)
    simpa [part,Pole.sector_top,p.nn,mark_val _ hs]
  refine (Folio.Sends.res_of_deg (ps := _ :: _) _).trans ?_
  change (sections ..).map ((b.Notch ..).map _) = 0
  rw [(h.fits.killed_back M hi cost).eq_zero _ (p.top mem ..).le, Functor.map_zero]

private lemma shift_here (p : Beam D E a.val.root (⊤ : Zones v) t) (x : Val D a M) :
    Deep (-t) x ↔ Deep 0 (grow p.le x) := by
  rw [Deep,Deep,grow,move_app, ← asP_pull]
  have e := p.depth_here a.valid M (-t)
  rw [neg_add_cancel] at e
  exact (congrArg (x ∈ asP ·) e).symm.to_iff

end Back

private lemma planted_left {i j k : ℝ} {x y : Spoke} {bw : ℝ → ℝ}
    (ik : i ≠ k) (jk : j ≠ k) (h : bw k < y.mass) :
    Planted bw k (edge i j x) (triangle i j k x y) := by
  refine ⟨by simp [ik.symm,jk.symm],?_,rfl,?_,?_⟩
  · ext l; simp; tauto
  · intro l hl; rw [(edge_leaf.mp hl).1]; simp [jk]
  · simpa [Aster.spoke]

variable {ρ : F.G → (M ⟶ M)} {z : LocalReadings B D M F v}

/-- Triangle propagation: buy a pole bound if it suffices on the connector
and pays the cost of absorbing the auxiliary pole. -/
lemma Accord.propagate (ok : Accord ρ z) {p a q : Window} {s t : ℝ}
    (mass : ∀ γ : F.G, B.bound D < (Spoke.single F γ a).mass)
    (cover : Covers p.transpose a q) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (pass : ∀ γ : F.G, Pass v γ p s t)
    (ha : AllDeep z a (-s)) (hq : AllDeep z q (-t)) :
    AllDeep z p (-t) := by
  intro j i ji γ
  obtain ⟨E,u⟩ := exists_beam D (B.live j.property) (⊤ : Zones v) ht
  obtain ⟨k,ik,jk⟩ := B.fresh i j
  have ij := ji.symm
  let a' := B.tri (n:=.laur v) i j k
    (short_local.single sees_local (γ:=γ⁻¹) (w:=p.transpose))
    (short_local.single sees_local (γ:=γ⁻¹) (w:=a))
  have l : B.localArc i j γ⁻¹ p.transpose ≤ a' := triangle_left (different jk)
  have r : B.localArc i k γ⁻¹ a ≤ a' := triangle_right
  have t' : B.localArc j k (1 : F.G) q ≤ a' := covers_triangle cover ij ik jk (one_mul _)
  have fl : B.localArc (v:=v) i j γ⁻¹ p.transpose ≤ B.localArc j i γ p := by
    simpa using (flip_succ (γ:=γ) (p:=p.transpose) (see:=sees_local (v:=v))
      (hp:=short_local) (s:=short_local) ji)
  apply (shift_here u _).mpr
  change Deep 0 (z.up u.le _ _ _ short_local)
  rw [(ok.up u.le).reverse ji fl]
  apply Deep.neg; apply Deep.coeff; apply Deep.step
  have ew : E.width k = D.width k := congrArg Pole.width (u.off _ (different jk).symm)
  refine deep_reflect (b:=a') (planted_left (different ik) (different jk)
    ((ew.le.trans (B.le_bound _ k)).trans_lt (mass γ⁻¹))) ?_
  rw [eq_sub_iff_add_eq.mpr ((ok.up u.le).triangle ij ik jk rfl l r t').symm]
  apply Deep.sub
  · unfold Readings.up
    rw [step_grow]
    have leaf : a'.val.Leaf (j : ℝ) := ⟨by simp [a'], different ji⟩
    refine absorb u leaf hs ?_ ((ha ik _).same r rfl)
    have spoke : a'.val.spoke j = Spoke.single F γ⁻¹ p.transpose := by
      simp [a',Aster.spoke,different jk]
    rw [spoke, ← Spoke.profile_transpose Spoke.valid_single, Spoke.transpose_single, inv_inv,
      Window.transpose_transpose]
    exact pass γ
  · exact (((shift_here u _).mp (hq jk _)).step t').coeff _

lemma plus_right (p q : Window) : p ≤ p + q :=
  fun t => le_add_of_nonneg_right (q.nonneg t)
lemma plus_left (p q : Window) : q ≤ p + q :=
  fun t => le_add_of_nonneg_left (p.nonneg t)

lemma Trim.recombine (h : Trim z) {l m r : Window} {i j : B.J} {d ε : ℝ} {γ : F.G}
    (ij : i ≠ j) (cheap : Cheap v ε γ l r)
    (L : Deep d (z i j γ (w:=l+m) short_local))
    (R : Deep d (z i j γ (w:=m+r) short_local)) :
    Deep (d-ε) (z i j γ (w:=l+m+r) short_local) := by
  let a := B.localArc (v:=v) i j γ
  have f (p q) : Refill j (a p).val (a q).val := refill_edge (different ij)
  have mono {p q} (h : p ≤ q) : (a p).val.wind j ≤ (a q).val.wind j := Spoke.single_mono h
  have e p : ((a p).val.spoke j).profile = ink γ p := rfl
  have l' := plus_right (l+m) r
  have r' : m+r ≤ l+m+r := by rw [add_assoc]; exact plus_left _ _
  have fk := D.forking (f ..) (f ..) (f ..) (mono l') (mono r') (mono (plus_left l m))
    (mono (plus_right m r)) (by simp only [e,ink_add,Seam.toProfile_add]; abel)
  obtain ⟨_,g,hg,_,fee⟩ := cheap
  rw [← h ij γ _ short_local l', Deep,step,move_app, ← asP_pull] at L
  rw [← h ij γ _ short_local r', Deep,step,move_app, ← asP_pull] at R
  refine Deep.weaken ?_ (sub_le_sub_left fee _)
  refine asP_le.mpr (D.detect fk (a _).valid (a _).valid (a _).valid (a _).valid ?_ M v d) ?_
  · rw [e,e,e,ink_add,Seam.toProfile_add,add_sub_cancel_left,ink_add,ink_add,
      Seam.toProfile_add,Seam.toProfile_add, add_assoc, add_sub_cancel_right]
    exact hg
  rw [asP_inf]
  exact ⟨L,R⟩

open Block.Menu
variable {p q : Window} {s t : ℝ}

lemma AllDeep.looser (h : AllDeep z p (-s)) (e : s ≤ t) : AllDeep z p (-t) :=
  fun _ _ ij γ => (h ij γ).weaken (neg_le_neg e)

lemma AllDeep.shrink (h : AllDeep z p t) (trim : Trim z) (e : q ≤ p) : AllDeep z q t := by
  intro i j ij γ
  rw [← trim ij γ _ short_local e]
  exact (h ij γ).same _ rfl

lemma AllDeep.recombine {l m r : Window} {ε : ℝ} (trim : Trim z)
    (cheap : ∀ γ : F.G, Cheap v ε γ l r)
    (L : AllDeep z (l+m) (-s)) (R : AllDeep z (m+r) (-s)) :
    AllDeep z (l+m+r) (-(s+ε)) := by
  intro i j ij γ
  rw [neg_add']
  exact trim.recombine ij (cheap γ) (L ij γ) (R ij γ)

lemma AllDeep.fit {s : ℝ≥0} (h : AllDeep z p (-s)) : Fits z p s := by
  intro i j ij γ
  apply (h ij γ).reg_grow
  change D i + _ ≤ B.widen D v _ i
  rw [Block.widen_at,pair_self]

lemma Fits.grow {s t : ℝ≥0} (h : Fits z p s) (e : s ≤ t) : Fits z p t := by
  intro i j ij γ
  simpa only [grow_grow] using (h ij γ).grow (B.widen_mono D v (pair_mono i j e))

lemma Fits.reverse {s : ℝ≥0} (h : Fits z p s) (ok : Accord ρ z) : Fits z p.transpose s := by
  intro i j ij γ
  rw [ok.reverse ij (flip_succ (s:=short_local) ij), map_neg, ← coeff_grow, ← step_grow]
  apply Deep.neg; apply Deep.coeff; apply Deep.step
  simpa only [grow_grow] using (h ij.symm γ⁻¹).grow (B.widen_mono D v (pair_comm j i s).le)

lemma Fits.join {s ε : ℝ≥0} (trim : Trim z)
    (cheap : ∀ γ : F.G, Cheap v ε γ p q)
    (hp : Fits z p s) (hq : Fits z q s) : Fits z (p+q) (s+ε) := by
  intro i j ij γ
  let d := B.le_widen D v (Block.Menu.pair i j s)
  have e := B.widen_mono D v (pair_mono i j (show s ≤ s+ε by simp))
  rw [← grow_grow _ d e]
  apply Deep.reg_grow (s:=ε)
  · change Deep _ (z.up d _ _ _ short_local)
    rw [← add_zero p, ← zero_sub]
    exact (trim.up d).recombine (m:=0) (d:=0) ij (cheap γ)
      (by rw [add_zero]; exact hp ij γ)
      (by rw [zero_add]; exact hq ij γ)
  · change B.widen D v _ i + _ ≤ B.widen D v _ i
    rw [Block.widen_at,Block.widen_at,pair_self,pair_self,NNReal.coe_add,add_smul, add_assoc]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery
