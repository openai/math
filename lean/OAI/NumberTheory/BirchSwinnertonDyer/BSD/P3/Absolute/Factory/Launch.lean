module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Factory.Band.Recording
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.WeilDegree

/-!
# Building the installation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Set _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Absolute.Factory

open P2 Raw SharedCat Filter
open scoped Cut Classical FastTower

variable {C : P4.Context} {b : Cabin C} {p : Nat.Primes} {D E : Sheet C} {M : FAb}

open scoped FastRoll

variable {m : Mode} {a a' : Wheel C (m.node p)}

variable {W : Coloring}

section
open Topology
variable (m : Mode) (u : Tile p W)

lemma dec : (m.node p).dec = (v p).decomp := by cases m <;> rfl

lemma flashes (w : (m.node p).Hue W.paint) :
    ∃ U : ZoneAt p, Over u.event U ∧
      ∀ g : G, (g • PlaceOver.origin (v p) ∈ U ↔ Shown (m.node p) u g) := by
  let f (g : G) := g • PlaceOver.origin (v p)
  have cont : Continuous f := continuous_id'.smul continuous_const
  have q : IsQuotientMap f := cont.isClosedMap.isQuotientMap cont (MulAction.exists_smul_eq G _)
  let s := f '' {g | W.paint g = u.color}
  have e : f ⁻¹' s = {g | Shown (m.node p) u g} := by
    ext g
    constructor
    · rintro ⟨x,hx,k⟩
      refine ⟨g⁻¹*x, ?_,by simpa using hx⟩
      rw [dec, ← PlaceOver.smul_origin_eq_iff,mul_smul]
      exact (congrArg (g⁻¹ • ·) k).trans (inv_smul_smul ..)
    · rintro ⟨d,hd,r⟩
      rw [dec] at hd
      exact ⟨g*d,r,by unfold f; rw [mul_smul,PlaceOver.smul_origin_eq_iff.mpr hd]⟩
  refine ⟨⟨s, ?_⟩, ?_, Set.ext_iff.mp e⟩
  · rw [← q.isClopen_preimage,e]
    simpa using (shown_hue w u).lc.isClopen_fiber True
  · rintro _ ⟨x,hx,rfl⟩; rw [Phase.place_of]; exact ⟨_,hx.2,rfl⟩

end

namespace Band
variable (S : Band b p M)

lemma glint_kernel (h : b.Covers D a.val) (u : Tile p W)
    (w : (m.node p).Hue W.paint)
    {P : Runs b.I p} (r : floor b p a.val ≤ P) (eq : P.d (b.axis a.val.root) = u.event) :
    kernelSubobject (S.record h ≫ D.act a (glint (m.node p) M u a.val.root)) ≤
      (S.hush m P D a.val).pull ((S.B.roll _).res r _) := by
  obtain ⟨U,o,g⟩ := flashes m u w
  have e : glint (m.node p) M u a.val.root = gleam M a U := by
    funext x; simp only [glint,gleam,spot,g]
  have l := label_glint w u M a.val.root_mem
  rw [e] at l ⊢
  exact S.record_act h l r (eq.symm ▸ o)

end Band

open Subobject

private lemma fixed {X Y Z : Curr C} (f : X ⟶ Y) (i : Y ⟶ Y) (g : Y ⟶ Z) (epi : Epi f)
    (e : i ≫ i = i) (h : kernelSubobject (f ≫ i) ≤ kernelSubobject (f ≫ g)) : i ≫ g = g := by
  rw [kernel_comp,kernel_comp] at h
  have k := push_mono f h
  rw [push_pull_of_epi,push_pull_of_epi] at k
  have l : imageSubobject (i - 𝟙 _) ≤ kernelSubobject i := by
    rw [image_le_kernel_iff,Preadditive.sub_comp,e,Category.id_comp,sub_self]
  have t := image_le_kernel_iff.mp (l.trans k)
  rwa [Preadditive.sub_comp,Category.id_comp,sub_eq_zero] at t

variable {J : Finset ℝ} {u : Bench C J p} {s : Faces J}

structure Stadium (b : Cabin C) (u : Bench C J p) (D : Sheet C) : Prop where
  range : (J : Set ℝ) ⊆ b.range
  room : b.Room D

lemma stadium (u : Bench C J p) (D : Sheet C) : ∃ b, Stadium b u D := by
  obtain ⟨b,h,r⟩ := ((Cabin.eventually_contains
      (show C.Block J from ⟨J.finite_toSet,u.alive⟩)).and (Cabin.eventually_room D)).exists
  exact ⟨b,h,r⟩

lemma Stadium.hit (s : Stadium b u D) {t : Faces J} (A : u.Key t) :
    b.Covers D (item A).val :=
  ⟨s.room, fun _ h => s.range (t.property.1 h), (item A).valid⟩

namespace Band
variable (S : Band b p M) (sized : Stadium b u D)

abbrev test : Specimen u D M b.I where
  B := S.B
  price := S.c
  sound := S.sound
  base := ⟨tick b p D,rfl,tick_pos b p D⟩
  unit :=
    letI := S.begin_iso u.mode sized.room (P := blankRow) rfl
    asIso (S.begin u.mode sized.room blankRow)
  axis := b.axis
  name := b.k
  section_name _ h := b.k_axis (sized.range h)

lemma ok {ℓ : Nat.Primes} (size : 7 ≤ J.card) (n : p ≠ ℓ) (hm : Common.Admissible {ℓ} M.obj) :
    (S.test sized).Ok := by
  exact ⟨fun P => S.away n hm P _, size⟩

lemma entry (P) :
    (S.test sized).entry P = S.begin u.mode sized.room P :=
  S.begin_res ..

lemma fuzz (A : u.Key s) (P) :
    (S.test sized).camera.fuzz A P = S.hush u.mode P D (item A).val := by
  apply le_antisymm
  · exact iSup₂_le fun i hi => le_iSup₂_of_le _ (mem_harp.mpr ⟨i,hi,rfl⟩) le_rfl
  · refine iSup₂_le fun e he => ?_
    obtain ⟨i,hi,rfl⟩ := mem_harp.mp he
    exact le_iSup₂_of_le i hi le_rfl

abbrev chart (A : u.Key s) : (S.test sized).camera.Chart A (tray D M A) where
  bar := S.record (a := item A) (sized.hit A)
  epi := S.record_epi (a := item A) (sized.hit A)
  kernel := (S.record_kernel (a := item A) (sized.hit A)).trans (S.fuzz ..).symm

lemma filter (A : u.Key s) (w : u.allows W) (z : ℝ → Tile p W) :
    D.act (item A) (glint u.n M (z (prong s)) (prong s)) ≫
      (S.chart sized A).proj (tag s z) = (S.chart sized A).proj (tag s z) := by
  refine fixed (S.chart sized A).bar _ _ (S.chart sized A).epi ?_ ?_
  · have l := label_glint w (z (prong s)) M (prong_mem s)
    rw [D.act_act (item A) l l]
    congr 1
    funext x; simp only [glint]; split <;> simp
  rw [Camera.Chart.bar_proj, kernel_comp ((S.test sized).camera.spot ..),
    Camera.kernel_chip, S.fuzz]
  apply S.glint_kernel (a := item A) (sized.hit A) (z (prong s)) w
    ((S.test sized).full_mask s (tag s z).mask)
  refine ((S.test sized).mask_at (tag s z).mask (prong_mem s)).trans ?_
  exact (Tag.covers s z).mask (prong_mem s)

def installation {ℓ : Nat.Primes} (size : 7 ≤ J.card)
    (n : p ≠ ℓ) (hm : Common.Admissible {ℓ} M.obj) :
    Installation (S.test sized) := by
  refine {
    ok := S.ok sized size n hm
    set := S.op
    unit := S.begin_op u.mode sized.room blankRow
    chart := S.chart sized
    unit_bar := ?_
    bar_natural := fun {_ _ A A'} h => S.record_pass (a := item A) (a' := item A')
      (sized.hit A) (sized.hit A') h
    bar_op := fun A => S.record_op (a := item A) (sized.hit A)
    filter := fun {_} A {_} w => S.filter sized A w
  }
  intro t A
  rw [S.entry]
  exact S.begin_record (a := item A) (sized.hit A)

end Band
end BSD.P3.Absolute.Factory

end OAI.NumberTheory.BirchSwinnertonDyer
