module
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Structural.Plus
import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Chart
open Sheet Sheet.Ob Sheet.Arr

variable {G : Sheet}

namespace Triple

variable (A B C : G.Ob) {f g : G.Arr} {x y z : G.El}

def zip (x y z : G.El) : G.El := (A ⊞ B).zip C (A.zip B x y) z

lemma zip_mem (x y z) : zip A B C x y z ∈ ((A ⊞ B) ⊞ C).full :=
  Ob.zip_mem ..

lemma zip_zero : zip A B C 0 0 0 = 0 := by
  rw [zip, zip_zero_zero, zip_zero_zero]

lemma zip_add (x y z x' y' z') :
    zip A B C (x+x') (y+y') (z+z') = zip A B C x y z + zip A B C x' y' z' := by
  rw [zip, Ob.zip_add, Ob.zip_add]; rfl

lemma exists_zip {a} (ha : a ∈ ((A ⊞ B) ⊞ C).full) :
    ∃ x ∈ A.full, ∃ y ∈ B.full, ∃ z ∈ C.full, zip A B C x y z = a := by
  obtain ⟨b,hb,z,hz,rfl⟩ := Ob.exists_zip ha
  obtain ⟨x,hx,y,hy,rfl⟩ := Ob.exists_zip hb
  exact ⟨x,hx,y,hy,z,hz,rfl⟩

/-- Permute so the outer pair (1,3) comes first. -/
def ac : G.Arr :=
  (A.plusAssoc C B).inv ⊚ (A.id ⊞ B.plusSwap C) ⊚ A.plusAssoc B C

lemma src_ac : (ac A B C).src = (A ⊞ B) ⊞ C := by unfold ac; wt
lemma tgt_ac : (ac A B C).tgt = (A ⊞ C) ⊞ B := by unfold ac; wt

lemma ac_zip (x y z) : ac A B C (zip A B C x y z) = zip A C B x z y := by
  rwₒ [ac, comp_apply, comp_apply, zip, plusAssoc_zip,
    plus_zip, tgt_id, tgt_plusSwap, plusSwap_zip, zip_id_left,
    inv_plusAssoc_zip]
  rfl

/- Graph cylinders with varying cut on the third axis. -/

def abG (f : G.Arr) : G.Cut :=
  (A ⊞ B).box C f.graph C.full

def acG (f : G.Arr) (U : G.Cut) : G.Cut :=
  (ac A B C).comap ((A ⊞ C).box B f.graph U)

def bcG (f : G.Arr) (U : G.Cut) : G.Cut :=
  (A.plusAssoc B C).comap (A.box (B ⊞ C) U f.graph)

lemma ab_le (f) : abG A B C f ≤ ((A ⊞ B) ⊞ C).full := box_le_full ..

lemma ac_le (f U) : acG A B C f U ≤ ((A ⊞ B) ⊞ C).full := by
  unfold acG; exact (src_ac A B C) ▸ comap_le_full ..

lemma bc_le (f U) : bcG A B C f U ≤ ((A ⊞ B) ⊞ C).full :=
  comap_le_full (A.plusAssoc B C) _

lemma mem_ab (hf : f :ₒ A ⟶ B) (hy : y ∈ B.full) (hz : z ∈ C.full) :
    zip A B C x y z ∈ abG A B C f ↔ f x = y := by
  rw [zip, abG, zip_mem_box (Ob.zip_mem ..) hz, and_iff_left hz,
    hf.zip_mem_graph hy]

lemma mem_ac (hf : f :ₒ A ⟶ C) {U} (hy : y ∈ B.full) (hz : z ∈ C.full) :
    zip A B C x y z ∈ acG A B C f U ↔ f x = z ∧ y ∈ U := by
  rw [acG, mem_comap, src_ac, and_iff_right (zip_mem ..), ac_zip, zip,
    zip_mem_box (Ob.zip_mem ..) hy, hf.zip_mem_graph hz]

lemma mem_bc (hf : f :ₒ B ⟶ C) {U} (hx : x ∈ A.full) (hz : z ∈ C.full) :
    zip A B C x y z ∈ bcG A B C f U ↔ x ∈ U ∧ f y = z := by
  rw [bcG, mem_comap, src_plusAssoc, and_iff_right (zip_mem ..), zip,
    plusAssoc_zip, zip_mem_box hx (Ob.zip_mem ..), hf.zip_mem_graph hz]

/-- Any cut projecting onto A,B, joined to a graph times C, gives the whole. -/
lemma sup_ab (hf : f :ₒ A ⟶ B) {U : G.Cut} (hu : U ≤ ((A ⊞ B) ⊞ C).full)
    (h : ∀ x ∈ A.full, ∀ y ∈ B.full, ∃ z ∈ C.full, zip A B C x y z ∈ U) :
    abG A B C f ⊔ U = ((A ⊞ B) ⊞ C).full := by
  refine le_antisymm (sup_le (ab_le ..) hu) (fun a ha => ?_)
  obtain ⟨x,hx,y,hy,z,hz,rfl⟩ := exists_zip A B C ha
  obtain ⟨t,ht,hw⟩ := h x hx y hy
  refine Cut.mem_sup.mpr ⟨zip A B C 0 0 (z-t), ?_, _, hw, ?_⟩
  · exact (mem_ab A B C hf B.full.zero_mem (C.full.sub_mem hz ht)).mpr (map_zero _)
  · rw [← zip_add, zero_add, zero_add, sub_add_cancel]

lemma sup_pair (hf : f :ₒ A ⟶ B) (hg : g :ₒ A ⟶ C) :
    abG A B C f ⊔ acG A B C g B.full = ((A ⊞ B) ⊞ C).full :=
  sup_ab A B C hf (ac_le ..) fun x _ _ hy =>
    ⟨_, hg.apply_mem x, (mem_ac A B C hg hy (hg.apply_mem x)).mpr ⟨rfl, hy⟩⟩

lemma inf_pair (hf : f :ₒ A ⟶ B) (hg : g :ₒ A ⟶ C) :
    abG A B C f ⊓ acG A B C g B.full =
      (A.plusAssoc B C).comap (f.pair g).graph := by
  apply Cut.ext_zip (inf_le_left.trans (ab_le ..)) (comap_le_full (A.plusAssoc B C) _)
  intro a ha z hz
  obtain ⟨x,-,y,hy,rfl⟩ := Ob.exists_zip ha
  rw [Cut.mem_inf, mem_comap, src_plusAssoc, and_iff_right (Ob.zip_mem ..),
    plusAssoc_zip, (hf.pair hg).zip_mem_graph (Ob.zip_mem ..), hf.pair_apply hg,
    zip_eq_iff (hf.apply_mem x) (hg.apply_mem x) hy hz, ← zip,
    mem_ab _ _ _ hf hy hz, mem_ac _ _ _ hg hy hz, and_iff_left hy]

lemma sup_comp (hf : f :ₒ A ⟶ B) (hg : g :ₒ B ⟶ C) :
    abG A B C f ⊔ bcG A B C g A.full = ((A ⊞ B) ⊞ C).full :=
  sup_ab A B C hf (bc_le ..) fun _ hx y _ =>
    ⟨_, hg.apply_mem y, (mem_bc A B C hg hx (hg.apply_mem y)).mpr ⟨hx, rfl⟩⟩

lemma proj_comp (hf : f :ₒ A ⟶ B) (hg : g :ₒ B ⟶ C) :
    ((A ⊞ C).fst B).map ((ac A B C).map (abG A B C f ⊓ bcG A B C g A.full)) =
      (g ⊚ f).graph := by
  apply le_antisymm
  · rintro _ ⟨_, ⟨a, h, rfl⟩, rfl⟩
    obtain ⟨h₁,h₂⟩ := Cut.mem_inf.mp h
    obtain ⟨x,hx,y,hy,z,hz,rfl⟩ := exists_zip A B C (ab_le A B C f h₁)
    rw [ac_zip, zip, fst_zip, id_zip, (hg.comp hf).zip_mem_graph hz, comp_apply]
    rw [mem_ab _ _ _ hf hy hz] at h₁
    rw [mem_bc _ _ _ hg hx hz] at h₂
    exact h₁.symm ▸ h₂.2
  · intro a ha
    obtain ⟨x,hx,z,hz,rfl⟩ := Ob.exists_zip ((hg.comp hf).graph_le_full ha)
    rw [(hg.comp hf).zip_mem_graph hz, comp_apply] at ha
    refine ⟨_, ⟨zip A B C x (f x) z, ⟨?_, ?_⟩, rfl⟩, ?_⟩
    · exact (mem_ab A B C hf (hf.apply_mem _) hz).mpr rfl
    · exact (mem_bc A B C hg hx hz).mpr ⟨hx, ha⟩
    · rw [ac_zip, zip, fst_zip, id_zip]

lemma sec_comp (hf : f :ₒ A ⟶ B) (g) :
    ((A ⊞ C).inr B).comap ((ac A B C).map (abG A B C f ⊓ bcG A B C g A.full)) = ⊥ := by
  apply bot_unique
  rintro y ⟨hy, a, h, e⟩
  obtain ⟨h₁,-⟩ := Cut.mem_inf.mp h
  obtain ⟨x,hx,b,hb,z,hz,rfl⟩ := exists_zip A B C (ab_le A B C f h₁)
  rw [ac_zip, zip, ← zip_zero_left,
    zip_eq_iff (Ob.zip_mem ..) hb (Cut.zero_mem _) hy, zip_eq_zero_iff hx hz] at e
  rw [mem_ab _ _ _ hf hb hz, e.1.1, map_zero, e.2] at h₁
  exact h₁.symm

lemma inf_copair (hf : f :ₒ A ⟶ C) (hg : g :ₒ B ⟶ C) :
    acG A B C f ⊥ ⊓ bcG A B C g ⊥ = ⊥ := by
  apply bot_unique
  intro a h
  obtain ⟨h₁,h₂⟩ := Cut.mem_inf.mp h
  obtain ⟨x,hx,y,hy,z,hz,rfl⟩ := exists_zip A B C (ac_le _ _ _ _ _ h₁)
  rw [mem_ac _ _ _ hf hy hz, Cut.mem_bot] at h₁
  rw [mem_bc _ _ _ hg hx hz, Cut.mem_bot] at h₂
  rw [← h₁.1, h₂.1, h₁.2, map_zero, zip_zero]
  exact Cut.zero_mem _

lemma sup_copair (hf : f :ₒ A ⟶ C) (hg : g :ₒ B ⟶ C) :
    acG A B C f ⊥ ⊔ bcG A B C g ⊥ = (f.copair g).graph := by
  have e {x y z} (hz : z ∈ C.full) :
      zip A B C x y z ∈ (f.copair g).graph ↔ f x + g y = z := by
    rwₒ [zip, (hf.copair hg).zip_mem_graph hz, copair_zip]
  refine le_antisymm (sup_le ?_ ?_) ?_
  · intro a ha
    obtain ⟨x,-,y,hy,z,hz,rfl⟩ := exists_zip A B C (ac_le _ _ _ _ _ ha)
    rw [mem_ac _ _ _ hf hy hz, Cut.mem_bot] at ha
    rw [e hz, ha.1, ha.2, map_zero, add_zero]
  · intro a ha
    obtain ⟨x,hx,y,-,z,hz,rfl⟩ := exists_zip A B C (bc_le _ _ _ _ _ ha)
    rw [mem_bc _ _ _ hg hx hz, Cut.mem_bot] at ha
    rw [e hz, ha.2, ha.1, map_zero, zero_add]
  · intro a ha
    obtain ⟨x,-,y,-,z,hz,rfl⟩ := exists_zip A B C ((hf.copair hg).graph_le_full ha)
    rw [e hz] at ha
    refine Cut.mem_sup.mpr ⟨zip A B C x 0 (f x), ?_, zip A B C 0 y (g y), ?_, ?_⟩
    · rw [mem_ac _ _ _ hf B.full.zero_mem (hf.apply_mem _)]
      exact ⟨rfl, Cut.zero_mem _⟩
    · rw [mem_bc _ _ _ hg A.full.zero_mem (hg.apply_mem _)]
      exact ⟨Cut.zero_mem _, rfl⟩
    · rw [← zip_add, add_zero, zero_add, ha]

end Triple

variable {S : Shell G} {c : Chart S ℝ} {A B C : S.F} {f g : G.Arr}

open Triple (ac abG acG bcG)

namespace Law
variable (hc : c.Law)

def triple (S : Shell G) (A B C : S.F) : S.F := S.plus (S.plus A B) C

include hc

lemma match_ac (a : S.Ok A) (b : S.Ok B) (z : S.Ok C) :
    c.Match (triple S A B C) (triple S A C B) (ac (S.η A) (S.η B) (S.η C)) :=
  ((hc.match_assoc a b z).trans hc (hc.match_swap23 a b z)).trans hc
    ((hc.match_assoc a z b).inv hc)

lemma box_reads {L R : G.Ob} {X Y : G.Cut} (hL : S.η A = L) (hR : S.η B = R)
    (hx : c.Reg A X) (hy : c.Reg B Y) :
    c.Reg (S.plus A B) (L.box R X Y) ∧
    c.deg (S.plus A B) (L.box R X Y) = c.deg A X + c.deg B Y := by
  subst L R
  exact ⟨hc.box hx hy, hc.deg_box hx hy⟩

lemma ab_reads (hf : c.Rational A B f) (z : S.Ok C) :
    c.Reg (triple S A B C) (abG (S.η A) (S.η B) (S.η C) f) ∧
    c.deg (triple S A B C) (abG (S.η A) (S.η B) (S.η C) f) =
      c.d A - c.pole A B f + c.d C := by
  obtain ⟨h,e⟩ := hc.box_reads (S.eta_plus ..) rfl hf.reg (hc.full z)
  rw [c.deg_graph] at e
  exact ⟨h,e⟩

lemma ac_reads {U} (hf : c.Rational A C f) (hu : c.Reg B U) :
    c.Reg (triple S A B C) (acG (S.η A) (S.η B) (S.η C) f U) ∧
    c.deg (triple S A B C) (acG (S.η A) (S.η B) (S.η C) f U) =
      c.d A - c.pole A C f + c.deg B U := by
  obtain ⟨h,e⟩ := hc.box_reads (S.eta_plus ..) rfl hf.reg hu
  rw [c.deg_graph] at e
  have m := hc.match_ac hf.ok_src (hc.ok hu) hf.ok_tgt
  exact ⟨m.comap hc h, (m.deg_comap hc h).trans e⟩

lemma bc_reads {U} (hf : c.Rational B C f) (hu : c.Reg A U) :
    c.Reg (triple S A B C) (bcG (S.η A) (S.η B) (S.η C) f U) ∧
    c.deg (triple S A B C) (bcG (S.η A) (S.η B) (S.η C) f U) =
      c.deg A U + (c.d B - c.pole B C f) := by
  obtain ⟨h,e⟩ := hc.box_reads rfl (S.eta_plus ..) hu hf.reg
  rw [c.deg_graph] at e
  have m := hc.match_assoc (hc.ok hu) hf.ok_src hf.ok_tgt
  exact ⟨m.comap hc h, (m.deg_comap hc h).trans e⟩

lemma deg_triple (a : S.Ok A) (b : S.Ok B) (z : S.Ok C) :
    c.deg (triple S A B C) ((S.η A ⊞ S.η B) ⊞ S.η C).full =
      c.d A + c.d B + c.d C := by
  rw [triple, ← S.eta_plus A B, ← S.eta_plus, ← d,
    hc.d_plus (S.ok_plus a b) z, hc.d_plus a b]

end Law

namespace Rational

lemma copair_aux (hc : c.Law) (hf : c.Rational A C f) (hg : c.Rational B C g) :
    c.Rational (S.plus A B) C (f.copair g) ∧
    c.pole (S.plus A B) C (f.copair g) ≤ c.pole A C f + c.pole B C g := by
  obtain ⟨hx,ex⟩ := hc.ac_reads hf (hc.bot hg.ok_src)
  obtain ⟨hy,ey⟩ := hc.bc_reads hg (hc.bot hf.ok_src)
  have ab := S.ok_plus hf.ok_src hg.ok_src
  constructor
  · refine ⟨ab, hf.ok_tgt, ?_, ?_⟩
    · rw [S.eta_plus]
      exact hf.on.copair hg.on
    · rw [← Triple.sup_copair _ _ _ hf.on hg.on]
      exact hc.sup hx hy
  · have h := hc.supermod hx hy
    rw [ex, ey, hc.deg_bot hf.ok_src, hc.deg_bot hg.ok_src,
      Triple.inf_copair _ _ _ hf.on hg.on, hc.deg_bot (hc.ok hx),
      Triple.sup_copair _ _ _ hf.on hg.on, Law.triple, c.deg_graph,
      hc.d_plus hf.ok_src hg.ok_src] at h
    linear_combination h

lemma pair_aux (hc : c.Law) (hf : c.Rational A B f) (hg : c.Rational A C g) :
    c.Rational A (S.plus B C) (f.pair g) ∧
    c.pole A (S.plus B C) (f.pair g) ≤ c.pole A B f + c.pole A C g := by
  obtain ⟨hx,ex⟩ := hc.ab_reads hf hg.ok_tgt
  obtain ⟨hy,ey⟩ := hc.ac_reads hg (hc.full hf.ok_tgt)
  have on : f.pair g :ₒ S.η A ⟶ S.η (S.plus B C) := by
    rw [S.eta_plus]
    exact hf.on.pair hg.on
  have m := hc.match_assoc hf.ok_src hf.ok_tgt hg.ok_tgt
  have reg : c.Reg (S.plus A (S.plus B C)) (f.pair g).graph := by
    apply (m.reg_comap_iff (by rw [S.eta_plus]; exact on.graph_le_full)).mp
    rw [← Triple.inf_pair _ _ _ hf.on hg.on]
    exact hc.inf hx hy
  refine ⟨⟨hf.ok_src, S.ok_plus hf.ok_tgt hg.ok_tgt, on, reg⟩, ?_⟩
  have h := hc.supermod hx hy
  rw [ex, ey, ← d, Triple.sup_pair _ _ _ hf.on hg.on,
    hc.deg_triple hf.ok_src hf.ok_tgt hg.ok_tgt,
    Triple.inf_pair _ _ _ hf.on hg.on, Law.triple, m.deg_comap hc reg, c.deg_graph] at h
  linear_combination h

lemma comp_aux (hc : c.Law) (hf : c.Rational A B f) (hg : c.Rational B C g) :
    c.Rational A C (g ⊚ f) ∧ c.pole A C (g ⊚ f) ≤ c.pole A B f + c.pole B C g := by
  obtain ⟨hx,ex⟩ := hc.ab_reads hf hg.ok_tgt
  obtain ⟨hy,ey⟩ := hc.bc_reads hg (hc.full hf.ok_src)
  have hi := hc.inf hx hy
  have h := hc.supermod hx hy
  rw [ex, ey, ← d, Triple.sup_comp _ _ _ hf.on hg.on,
    hc.deg_triple hf.ok_src hf.ok_tgt hg.ok_tgt] at h
  have m := hc.match_ac hf.ok_src hf.ok_tgt hg.ok_tgt
  have j := hc.separate_right (S.ok_plus hf.ok_src hg.ok_tgt) hf.ok_tgt (m.map hc hi)
  rw [S.eta_plus, Triple.proj_comp _ _ _ hf.on hg.on,
    Triple.sec_comp _ _ _ hf.on,
    c.deg_graph, hc.deg_bot hf.ok_tgt] at j
  refine ⟨⟨hf.ok_src, hg.ok_tgt, hg.on.comp hf.on, j.1⟩, ?_⟩
  rw [← m.eq hi, Law.triple] at h
  linear_combination h + j.2.2

theorem pair (hf : c.Rational A B f) (hc : c.Law) (hg : c.Rational A C g) :
    c.Rational A (S.plus B C) (f.pair g) :=
  (pair_aux hc hf hg).1

theorem pole_pair (hf : c.Rational A B f) (hc : c.Law) (hg : c.Rational A C g) :
    c.pole A (S.plus B C) (f.pair g) ≤ c.pole A B f + c.pole A C g :=
  (pair_aux hc hf hg).2

theorem copair (hf : c.Rational A C f) (hc : c.Law) (hg : c.Rational B C g) :
    c.Rational (S.plus A B) C (f.copair g) :=
  (copair_aux hc hf hg).1

theorem pole_copair (hf : c.Rational A C f) (hc : c.Law) (hg : c.Rational B C g) :
    c.pole (S.plus A B) C (f.copair g) ≤ c.pole A C f + c.pole B C g :=
  (copair_aux hc hf hg).2

theorem comp (hg : c.Rational B C g) (hc : c.Law) (hf : c.Rational A B f) :
    c.Rational A C (g ⊚ f) :=
  (comp_aux hc hf hg).1

theorem pole_comp (hg : c.Rational B C g) (hc : c.Law) (hf : c.Rational A B f) :
    c.pole A C (g ⊚ f) ≤ c.pole A B f + c.pole B C g :=
  (comp_aux hc hf hg).2

end Rational

namespace Integral

theorem pair (hf : c.Integral A B f) (hc : c.Law) (hg : c.Integral A C g) :
    c.Integral A (S.plus B C) (f.pair g) := by
  obtain ⟨h, le⟩ := Rational.pair_aux hc hf.toRational hg.toRational
  apply h.integral_of_nonpos hc
  rwa [hf.pole_eq, hg.pole_eq, zero_add] at le

theorem copair (hf : c.Integral A C f) (hc : c.Law) (hg : c.Integral B C g) :
    c.Integral (S.plus A B) C (f.copair g) := by
  obtain ⟨h, le⟩ := Rational.copair_aux hc hf.toRational hg.toRational
  apply h.integral_of_nonpos hc
  rwa [hf.pole_eq, hg.pole_eq, zero_add] at le

theorem comp (hg : c.Integral B C g) (hc : c.Law) (hf : c.Integral A B f) :
    c.Integral A C (g ⊚ f) := by
  obtain ⟨h, le⟩ := Rational.comp_aux hc hf.toRational hg.toRational
  apply h.integral_of_nonpos hc
  rwa [hf.pole_eq, hg.pole_eq, zero_add] at le

end Integral
end OAI.NumberTheory.BSD.RADCOM.Chart
