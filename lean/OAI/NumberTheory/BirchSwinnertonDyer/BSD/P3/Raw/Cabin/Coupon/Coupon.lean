module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Twig.Twig
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Tab
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Rotor

/-!
# Euler calculation on star slots

Application of leaf differences in a test cabin. Here we compare the
Euler length directly to the rectangle length. Factors of passive
widths are cancelled.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Coupon

open P2 Twig SharedCat P4

variable {C : Context} (b : Cabin C) (a : Spokes) (D : Sheet C) (o : Ceiling)

abbrev hub := b.axis a.root
abbrev todo := Fits.shaft b a
abbrev rows := (leaves a).image b.axis
abbrev allRows := Finset.univ.erase (hub b a)
abbrev extras := allRows b a \ rows b a
abbrev passive := ∏ i ∈ extras b a, D.width (b.k i)

def seams (i : b.I) : Cut Seam :=
  ⟨(a.spoke (b.k i)).seam, Spoke.seam_nonneg _⟩

lemma mem_rows (i) : i ∈ rows b a ↔ i ∈ todo b a := by
  simp [rows,todo,Fits.shaft,leaves]

lemma width (i) :
    (b.top D a o).width i = D.width (b.k i) + if i = hub b a then Wide.deg o else 0 := by
  rw [top,rect,rise_apply,Twist.width_add,Pi.add_apply,Twist.width_rectangle,Twist.width_unary]
  rw [show mass (Pole.uniform o) = Wide.deg o from Pole.width_uniform _]
  rfl

abbrev tip := chip (hub b a) (seams b a) (todo b a) (b.top D a o)

lemma tip_idle {i} (hi : i ∈ extras b a) :
    tip b a D o i = pack (D.width (b.k i)) 0 := by
  obtain ⟨h,h'⟩ := Finset.mem_sdiff.mp hi
  simp [tip,chip,mt (mem_rows ..).mpr h',leaf,width,(Finset.mem_erase.mp h).1]

def cutPrice (w : Spoke) (t : ℝ) :=
  pack w.mass (w.nu * (t - w.mass) + w.profile.energy)

lemma price_eq (w : Spoke) (t : ℝ) :
    cutPrice w t = pack t 0 -
      root (-mass (rev w.seam)) * pack (t - mass w.seam) (-rrEnergy (-w.seam)) := by
  have neg : rrEnergy (-w.seam) = w.profile.energy := Profile.energy_neg _
  rw [neg,show mass w.seam = w.mass from rfl,
    show mass (rev w.seam) = w.nu from w.seam.mass_rev]
  ext <;> simp [cutPrice,root]

lemma passive_pack :
    ∏ i ∈ extras b a, tip b a D o i = pack (passive b a D) 0 := by
  change _ = (TrivSqZeroExt.inlHom ℝ ℝ) (passive b a D)
  rw [passive,map_prod]
  exact Finset.prod_congr rfl (fun _ hi => tip_idle b a D o hi)

variable {a b} (h : b.Fits a)
include h

lemma rows_subset : rows b a ⊆ allRows b a :=
  fun _ hi => Finset.mem_erase.mpr
    ⟨ne_of_mem_of_not_mem ((mem_rows ..).mp hi) h.not_shaft,Finset.mem_univ _⟩

lemma tip_active {i} (hi : i ∈ rows b a) :
    tip b a D o i = cutPrice (a.spoke (b.k i)) (D.width (b.k i)) := by
  simp [tip,chip,(mem_rows ..).mp hi,leaf,dropCoin,width,
    (Finset.mem_erase.mp (rows_subset h hi)).1,price_eq,seams]

lemma rows_prod {M : Type*} [CommMonoid M] (f : b.I → M) (g : ℝ → M)
    (e : ∀ i ∈ rows b a, f i = g (b.k i)) :
    ∏ i ∈ rows b a, f i = ∏ i ∈ leaves a, g i := by
  have s : (leaves a : Set ℝ) ⊆ b.range := fun _ hi => h (Finset.mem_of_mem_erase hi)
  rw [rows,Finset.prod_image (b.axis_inj.mono s)]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [e _ (Finset.mem_image_of_mem _ hi), b.k_axis (s hi)]

lemma hub_k : b.k (hub b a) = a.root := b.k_axis h.hub

lemma width_prod :
    ∏ i, D.width (b.k i) = passive b a D * D.area a := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (hub b a)),hub_k h,
    ← Finset.prod_sdiff (rows_subset h),rows_prod h _ D.width (by intros; rfl),mul_left_comm,
    Sheet.area,← Finset.mul_prod_erase _ _ a.root_mem]

lemma value_eq :
    (value (hub b a) (seams b a) (todo b a) (b.top D a o)).snd =
      passive b a D * D.census a (Wide.deg o) := by
  change (root ((b.top D a o).width (hub b a)) * ∏ i ∈ allRows b a, tip b a D o i).snd = _
  rw [width,ite_eq_left rfl,hub_k h, ← Finset.prod_sdiff (rows_subset h),
    rows_prod h _ (fun i => cutPrice (a.spoke i) (D.width i)) (fun _ hi => tip_active D o h hi),
    passive_pack,mul_left_comm,Twig.split,pack_fst,pack_snd,zero_mul,add_zero,weighted]
  rfl

lemma spokes_eq :
    b.spokes a = (todo b a).map (fun i => seamCut i (hub b a) (seams b a i)) := by
  rw [spokes,todo,Fits.shaft,List.map_map]
  refine List.map_congr_left fun i hi => ?_
  have m := h (Finset.mem_of_mem_erase (Finset.mem_toList.mp hi))
  simp [seam,seams,b.k_axis m,hub]

lemma euler {s : SlotStat b.T} {c} (hs : s.Agrees Finset.univ [] c) :
    s.euler (b.spokes a) (b.top D a o) * D.area a =
      (c * ∏ i, D.width (b.k i)) * D.census a (Wide.deg o) := by
  have e := Twig.euler (r := hub b a) (seams b a) (todo b a) (b.top D a o) hs
    (fun i _ j _ => by simp) (List.nodup_cons.mpr ⟨h.not_shaft,h.shaft_nodup⟩)
  rw [List.append_nil,← spokes_eq h,value_eq D o h] at e
  rw [e,width_prod D h]; ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Coupon
