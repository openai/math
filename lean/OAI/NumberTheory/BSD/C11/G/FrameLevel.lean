module

public import OAI.NumberTheory.BSD.C11.G.Frames
public import OAI.NumberTheory.BSD.C11.G.Accord
import OAI.NumberTheory.BSD.Cat.Form.ChartCancel
import OAI.NumberTheory.BSD.C09.Chart.PiSheet

/-!
# Strictness of the frame relations

Use strict monomorphisms and epimorphisms in a degree chart to
construct `Level` presentations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C11.G
open ShaFiniteness Stage Obj

section
variable {C : Stage} [C.Full] {P : Palette C} {x y z : P.Expr}

namespace Level

variable {D : Chart P}

lemma epi {f : P.obj x ⟶ₒ P.obj y} (hf : D.StrictEpi x y f) :
    Level (D.d x) (D.d y) (D.paired x y) (.epi f hf.surjective) where
  bot := by simpa using hf.integral.reg_ker
  pull U := by
    rw [Subquot.epi_pull, Subquot.epi_pull, hf.extd_comap]
    rfl
  graph := by
    rw [Subquot.epi_pull, Hom.comap_top]
    exact hf.integral


lemma mono {f : P.obj y ⟶ₒ P.obj x} (hf : D.SatMono y x f) :
    Level (D.d x) (D.d y) (D.paired x y) (.mono f hf.injective) where
  bot := by simp
  pull U := by simp [hf.extd_map]
  graph := by
    rw [← D.paired_swap, Subquot.mono_pull, hf.extd_map]
    have k : (prodComm ..).cut (Subquot.mono f hf.injective).r.cut = f.graph := by
      ext ⟨a,b⟩
      change (prodComm ..) (b,a) ∈ _ ↔ _
      rw [Iso.apply_mem_cut]
      rfl
    rw [k]
    exact hf.integral

private def packed (x y : P.Expr) (q : (P.obj x).Subquot (P.obj y)) :
    (P.obj (P.pair x y)).Cut :=
  (P.pairIso x y).symm.cut q.r.cut

omit [C.Full] in
private lemma mem_packed {q : (P.obj x).Subquot (P.obj y)} {a b} :
    P.pack x y a b ∈ packed x y q ↔ q.r a b :=
  (P.pairIso x y).symm.apply_mem_cut (a,b) q.r.cut

private lemma extd_packed (D : Chart P) (x y : P.Expr) (q : (P.obj x).Subquot (P.obj y)) :
    (D.paired x y).extd q.r.cut = (D.d (P.pair x y)).extd (packed x y q) := rfl

variable {q : (P.obj x).Subquot (P.obj y)}

lemma embed (h : Level (D.d x) (D.d y) (D.paired x y) q)
    {f : P.obj x ⟶ₒ P.obj z} (hf : D.SatMono x z f) :
    Level (D.d z) (D.d y) (D.paired z y)
      ((Subquot.mono f hf.injective).trans q) where
  bot := by simpa [hf.reg_map] using h.bot
  pull U := by simp only [Subquot.trans_pull, Subquot.mono_pull, hf.extd_map]; exact h.pull U
  graph := by
    have k : packed z y ((Subquot.mono f hf.injective).trans q) =
        (P.pairMap x y z y f (P.obj y).id).map (packed x y q) := by
      ext t
      induction t using P.pairInduction with
      | mk a b =>
        rw [mem_packed, Subquot.trans_r, Hom.mem_map]
        simp only [Subquot.mono_r]
        constructor
        · rintro ⟨w, rfl, hw⟩
          exact ⟨_, mem_packed.mpr hw, P.pairMap_pack ..⟩
        · rintro ⟨t,ht,e⟩
          induction t using P.pairInduction with
          | mk c d =>
            rw [P.pairMap_pack, P.pack_eq_pack] at e
            obtain ⟨rfl,rfl⟩ := e
            exact ⟨c,rfl,mem_packed.mp ht⟩
    rw [Subquot.trans_pull, Subquot.mono_pull, hf.extd_map, extd_packed, k,
      (hf.pairMap (D.satMono_id y)).extd_map, ← extd_packed, h.graph]


lemma lift (h : Level (D.d x) (D.d y) (D.paired x y) q)
    {f : P.obj z ⟶ₒ P.obj x} (hf : D.StrictEpi z x f) :
    Level (D.d z) (D.d y) (D.paired z y)
      ((Subquot.epi f hf.surjective).trans q) where
  bot := by simpa [hf.reg_comap] using h.bot
  pull U := by
    rw [Subquot.trans_pull, Subquot.trans_pull, Subquot.epi_pull, Subquot.epi_pull,
        hf.extd_comap, hf.extd_comap, h.pull, add_assoc]
  graph := by
    have k : packed z y ((Subquot.epi f hf.surjective).trans q) =
        (P.pairMap z y x y f (P.obj y).id).comap (packed x y q) := by
      ext t
      induction t using P.pairInduction
      simp [mem_packed, Subquot.trans_r]
    rw [Subquot.trans_pull, Subquot.epi_pull, hf.extd_comap, extd_packed, k,
      (hf.pairMap (D.strictEpi_id y)).extd_comap, ← extd_packed, h.graph,
      P.pairMap_ker, D.add]
    rw [show (P.obj y).id.ker = ⊥ from Cut.ext (fun _ => Iff.rfl), Degree.extd_bot, add_zero]

end Level

/-- A projector that separates two cuts forces the upper bound on
the degree of their sum; in particular this applies to cuts in
different coordinate blocks. -/
lemma split_degree {D : Chart P} {f : P.obj x ⟶ₒ P.obj x} (hf : D.Integral x x f)
    {U V} (hu : (D.d x).reg U) (hv : (D.d x).reg V)
    (kill : ∀ a ∈ U, f a = 0) (keep : ∀ a ∈ V, f a = a) :
    U ⊓ V = ⊥ ∧ (D.d x).d (U ⊔ V) ≤ (D.d x).d U + (D.d x).d V := by
  refine ⟨bot_unique (fun a ha => (keep a ha.2).symm.trans (kill a ha.1)), ?_⟩
  have hm : f.map (U ⊔ V) = V := by
    ext a
    rw [Hom.mem_map]
    constructor
    · rintro ⟨b,hb,rfl⟩
      obtain ⟨u,hu',v,hv',rfl⟩ := Cut.mem_sup.mp hb
      rwa [map_add, kill u hu', keep v hv', zero_add]
    · intro h
      exact ⟨a, (show V ≤ U ⊔ V from le_sup_right) h, keep a h⟩
  have hk : (U ⊔ V) ⊓ f.ker = U := by
    refine le_antisymm ?_ (le_inf le_sup_left (fun a ha => kill a ha))
    rintro b ⟨hb,h⟩
    obtain ⟨u,hu',v,hv',rfl⟩ := Cut.mem_sup.mp hb
    change f (u + v) = 0 at h
    rw [map_add, kill u hu', keep v hv', zero_add] at h
    rwa [h, add_zero]
  have h := hf.le_ker_add (U ⊔ V)
  rwa [hm, hk, (D.d x).extd_eq ((D.d x).reg_sup hu hv), (D.d x).extd_eq hu,
      (D.d x).extd_eq hv, ← WithBot.coe_add, WithBot.coe_le_coe] at h

end

variable {C : Stage} {W : C.Obj}

lemma hit_comp {ι κ ρ : Type} [Finite ι] [Finite κ] [Finite ρ]
    (W : C.Obj) (f : ρ → Option κ) (g : κ → Option ι) :
    (hit W f).comp (hit W g) = hit W (fun i => (f i).bind g) := by
  ext a
  funext i
  rw [Hom.comp_apply, hit_apply, hit_apply]
  cases f i
  · rfl
  · exact hit_apply ..

lemma hit_integral [C.Full] (D : ColumnChart W) {ι κ : Type} [Finite ι] [Finite κ]
    (f : κ → Option ι) :
    D.chart.Integral (.copies W ι) (.copies W κ) (hit W f) := by
  rw [D.integral_into]
  intro j
  change D.chart.Integral (.copies W ι) (.one W)
    ((eval (fun _ : κ => W) j).comp (hit W f))
  rw [eval_hit]
  cases f j
  · exact D.chart.integral_zero ..
  · exact D.integral_copies_eval _


namespace Wiring
variable (b : Wiring)

/-- Column indices of the master ambient. -/
abbrev All := Σ f : Bool × Bool, b.I f.1 f.2

def putKey (pos pm : Bool) (a : b.All) : Option (b.I pos pm) :=
  if h : a.1 = (pos,pm) then some (cast (congrArg (fun r => b.I r.1 r.2) h) a.2) else none

def getKey (pos pm : Bool) (i : b.I pos pm) : Option b.All := some ⟨(pos,pm),i⟩

def crossKey (p m : Bool) (a : b.All) : Option b.All :=
  ((b.putKey false m a).bind (b.cell p m)).bind (b.getKey true p)

variable (W : C.Obj)

def put (pos pm : Bool) : C.copies (b.I pos pm) W ⟶ₒ C.copies b.All W :=
  hit W (b.putKey pos pm)

def get (pos pm : Bool) : C.copies b.All W ⟶ₒ C.copies (b.I pos pm) W :=
  hit W (b.getKey pos pm)

lemma get_put (pos pm : Bool) (a) : b.get W pos pm (b.put W pos pm a) = a := by
  funext i
  simp [get, put, hit_apply, getKey, putKey]

lemma comp (pos pm : Bool) :
    (b.get W pos pm).comp (b.put W pos pm) = (C.copies (b.I pos pm) W).id :=
  Hom.ext (b.get_put W pos pm)

lemma put_injective (pos pm : Bool) : Function.Injective (b.put W pos pm) :=
  Function.LeftInverse.injective (b.get_put W pos pm)


lemma get_put_ne {s t s' t' : Bool} (h : (s,t) ≠ (s',t')) (a) :
    b.get W s t (b.put W s' t' a) = 0 := by
  funext i
  simp [get, put, hit_apply, getKey, putKey, h]
  rfl

lemma cross_put (p m : Bool) (a) :
    hit W (b.crossKey p m) (b.put W true p a) =
      b.put W false m (b.wire W p m a) := by
  have h : hit W (b.crossKey p m) =
      ((b.put W false m).comp (b.wire W p m)).comp (b.get W true p) := by
    rw [put, wire, get, hit_comp, hit_comp]
    rfl
  rw [h, Hom.comp_apply, b.get_put]
  rfl

variable {W} [C.Full]

lemma satMono_put (D : ColumnChart W) (pos pm : Bool) :
    D.chart.SatMono (.copies W (b.I pos pm)) (.copies W b.All) (b.put W pos pm) :=
  (hit_integral D _).satMono_of_split (hit_integral D (b.getKey pos pm)) (b.comp W pos pm)

end Wiring

namespace Frames

variable {b : Wiring} {R : (Palette.sheets W).Domain} {Y : C.Obj}
variable (f : Frames b R Y)

/-- Rank part of validity. -/
structure Exact : Prop where
  incl (p) : Function.Injective (f.incl p)
  onto (p) : Function.Surjective (f.onto p)
  proj (m) : Function.Surjective (f.proj m)
  into (m) : Function.Injective (f.into m)

lemma Valid.exact [C.Full] {f : Frames b R Y} {y D} (h : f.Valid y D) : f.Exact :=
  ⟨fun p => (h.incl p).injective, fun p => (h.onto p).surjective,
    fun m => (h.proj m).surjective, fun m => (h.into m).injective⟩

variable (e : f.Exact)

/-- Each frame is a subquotient presentation. -/
def localQ : (pos pm : Bool) → (C.copies (b.I pos pm) W).Subquot Y
  | true, p =>
    (Subquot.mono _ (e.incl p)).trans (.epi _ (e.onto p))
  | false, m =>
    (Subquot.epi _ (e.proj m)).trans (.mono _ (e.into m))

lemma local_carries (p m : Bool) :
    (f.localQ e true p).Sq (f.localQ e false m) (b.wire W p m) Y.id := by
  intro w y
  simp only [localQ, Subquot.trans_r, Subquot.mono_r, Subquot.epi_r]
  rintro ⟨u,rfl,rfl⟩
  exact ⟨_,f.square p m u,rfl⟩

/-- Presentations in a single ambient, with common indexing across
stages and limit. -/
def present : Present (C.copies b.All W) Y where
  q pos pm := (Subquot.mono _ (b.put_injective W pos pm)).trans (f.localQ e pos pm)
  cross p m := hit W (b.crossKey p m)
  carries p m := by
    intro w y
    simp only [Subquot.trans_r, Subquot.mono_r]
    rintro ⟨u,rfl,hu⟩
    exact ⟨_, (b.cross_put W p m u).symm, f.local_carries e p m hu⟩

lemma present_pull (pos pm U) :
    ((f.present e).q pos pm).pull U =
      (b.put W pos pm).map ((f.localQ e pos pm).pull U) := by simp [present]

lemma present_mark (pos pm) :
    (f.present e).mark pos pm = (b.put W pos pm).map (f.mark pos pm) := by
  cases pos <;> simp [Present.mark, present_pull, mark, localQ]

lemma present_cross (p m) :
    (f.present e).cross p m = hit W (b.crossKey p m) := rfl

open Palette Window
variable [C.Full]

namespace Valid
variable {f}

lemma local_level {y : R.Win Y} {D : Chart R.palette} (h : f.Valid y D)
    (pos pm) :
    Level (D.d (full R (Sheet.copies W (b.I pos pm))).expr) (D.d y.expr)
      (D.paired (full R (Sheet.copies W (b.I pos pm))).expr y.expr)
      (f.localQ h.exact pos pm) := by
  cases pos
  · exact (Level.mono (h.into pm)).lift (h.proj pm)
  · exact (Level.epi (h.onto pm)).embed (h.incl pm)

variable {y : R.Win Y} (D : ColumnChart W) (r : R ≤ D.chart.domain)
variable (h : f.Valid y (D.chart.windows r))

private lemma sat_window (b : Wiring) (pos pm) :
    (D.chart.windows r).SatMono
      (full R (Sheet.copies W (b.I pos pm))).expr (full R (Sheet.copies W b.All)).expr
      (b.put W pos pm) :=
  ((D.chart.integral_full r).mpr (hit_integral D (b.putKey pos pm))).satMono_of_split
    ((D.chart.integral_full r).mpr (hit_integral D (b.getKey pos pm))) (b.comp W pos pm)

include h

lemma level (pos pm) :
    Level (D.copies b.All) (D.chart.window r y)
      ((D.chart.windows r).paired (full R (Sheet.copies W b.All)).expr y.expr)
      ((f.present h.exact).q pos pm) := by
  have l := (h.local_level pos pm).embed (sat_window D r b pos pm)
  rw [Chart.windows_d, Chart.window_full] at l
  exact l


lemma slider (pos pm) (hne : ¬(pos = true ∧ pm = false)) :
    Slider (D.copies b.All) ((f.present h.exact).q pos pm) (f.present h.exact).base := by
  have l := h.level D r pos pm
  have k := h.level D r true false
  have proj : D.chart.Integral (.copies W b.All) (.copies W b.All)
      ((b.put W true false).comp (b.get W true false)) :=
    (hit_integral D (b.putKey true false)).comp (hit_integral D (b.getKey true false))
  obtain ⟨h₁,h₂⟩ := split_degree proj l.top k.top (fun a ha => by
    rw [f.present_pull] at ha
    obtain ⟨u,-,rfl⟩ := Hom.mem_map.mp ha
    rw [Hom.comp_apply, b.get_put_ne W (Ne.symm (fun c => hne (Prod.ext_iff.mp c))), map_zero])
    (fun a ha => by
      rw [f.present_pull] at ha
      obtain ⟨u,-,rfl⟩ := Hom.mem_map.mp ha
      rw [Hom.comp_apply, b.get_put])
  refine Level.slider l k ?_ h₁ h₂
  let s := full R (Sheet.copies W b.All)
  have he : D.copies b.All = (D.chart.windows r).d s.expr := by
    rw [Chart.windows_d, Chart.window_full]
    rfl
  rw [he]
  exact ⟨(D.chart.windows r).paired_prod s.expr y.expr⟩

omit h in
lemma d_mark (f : Frames b R Y) (e : f.Exact) (pos pm) :
    (D.copies b.All).d ((f.present e).mark pos pm) =
      (D.copies (b.I pos pm)).d (f.mark pos pm) := by
  rw [f.present_mark]
  exact (b.satMono_put D pos pm).d_map _

lemma degree (pos pm) (hz : (D.copies (b.I pos pm)).d (f.mark pos pm) = 0) :
    let P := f.present h.exact
    let d := (D.copies b.All).d
    d ((P.q pos pm).pull ⊥) =
      if pos then -(d (P.base.pull ⊤) - d (P.base.pull ⊥)) else 0 := by
  intro P d
  have k : d (P.mark pos pm) = 0 := (d_mark D f h.exact pos pm).trans hz
  cases pos
  · exact k
  · let t := (D.chart.window r y).d ⊤
    have eq (m) : d ((P.q true m).pull ⊤) = d ((P.q true m).pull ⊥) + t :=
      (h.level D r true m).d_pull (D.chart.window r y).reg_top
    change d ((P.q true pm).pull ⊤) = 0 at k
    rw [ite_eq_left rfl, Present.base, eq, add_sub_cancel_left]
    exact eq_neg_of_add_eq_zero_left ((eq pm).symm.trans k)

end Valid

/-- Initially the presentation relation has degree zero in the mixed object. -/
lemma Valid.graph_zero (s : Sheet W)
    {f : Frames b R s.obj} (D : ColumnChart W) (r : R ≤ D.chart.domain)
    (h : f.Valid (full R s) (D.chart.windows r))
    (pos pm) (hz : (D.copies (b.I pos pm)).d (f.mark pos pm) = 0)
    (ht : (D.d s).d ⊤ = 0) :
    (D.d ((Sheet.copies W b.All).pair s)).extd ((f.present h.exact).graph pos pm) = 0 := by
  have k := h.level D r pos pm
  rw [Chart.window_full, Chart.windows_paired_full, ColumnChart.paired] at k
  rw [Present.graph, k.graph, Degree.extd_eq _ k.top, ← WithBot.coe_zero, WithBot.coe_eq_coe]
  have v := (Valid.d_mark D f h.exact pos pm).trans hz
  cases pos
  · rw [k.d_pull (D.d s).reg_top]
    exact (congrArg₂ (· + ·) v ht).trans (add_zero _)
  · exact v

end Frames
end OAI.NumberTheory.BSD.C11.G
