module
public import OAI.NumberTheory.BSD.RADCOM.C11.Pad.Defs
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Symmetry
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.BareTheory
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Ten
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Unzip
import OAI.NumberTheory.BSD.RADCOM.C03.Stack.Chart
import OAI.NumberTheory.BSD.RADCOM.C03.Stack.Amp
import OAI.NumberTheory.BSD.RADCOM.C03.Stack.Unzip
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.PackAmp
import OAI.NumberTheory.BSD.RADCOM.Cat.Weave.Interchange

/-!
# Lifting a pad to words

Spectator pack, horizontal packs, readiness.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Diag Finset
universe u

variable [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι} [FreeUl U]
  {W V D : Coh} [W.Here] [V.Here] [D.Here]
  {F : W.Strong V} {L : Joint U V D} {G : QGroup} {Φ : CoreAction W G} {M : Rig F L Φ}

namespace Diag.Pack.Isom

variable [Pack.Theory.{u}]

theorem interchange_padded {S T A B : Pack F L} {X Y Z Z'}
    (hs : S.base = X) (ht : T.base = Y) (ha : A.base = Z) (hb : B.base = Z') :
    ((S*T) * (A*B)).Isom ((S*A) * (T*B)) (X.interchange Y Z Z') := by
  subst X Y Z Z'
  unfold Ob.interchange
  simpa only [mul_assoc] using ((id S).mul (swap T A)).mul (id B)

variable {I : Type*} {A B : I → Pack F L} {X Y : I → D.G.Ob}

theorem unzipWord (l : List I) (ha : ∀ i, (A i).base = X i) (hb : ∀ i, (B i).base = Y i) :
    (l.ten fun i => A i * B i).Isom (l.ten A * l.ten B) (Ob.unzipWord l X Y) := by
  obtain rfl : X = fun i => (A i).base := (funext ha).symm
  obtain rfl : Y = fun i => (B i).base := (funext hb).symm
  induction l with
  | nil =>
    simp only [List.ten_nil, Ob.unzipWord_nil, mul_one]
    exact one
  | cons i l ih =>
    rw [Ob.unzipWord_cons, List.ten_cons, List.ten_cons, List.ten_cons, ← base_mul]
    exact (interchange_padded rfl rfl (base_list_ten l A) (base_list_ten l B)).comp
      ((id _).mul ih)

theorem unzipTen (s : Finset I) (ha : ∀ i, (A i).base = X i) (hb : ∀ i, (B i).base = Y i) :
    (s.ten fun i => A i * B i).Isom (s.ten A * s.ten B) (Ob.unzipTen s X Y) :=
  unzipWord _ ha hb

end Diag.Pack.Isom

namespace Diag.Rig.Ready

variable [BareTheory.{u}] [F.Here] [Shifted L] [Φ.Optimal]
  {I : Type*} {A : I → Pack F L} {B : I → ZSeq G ι → D.C.Ob} {c : I → ι → ℝ}

theorem ten_list {l : List I} (h : ∀ i ∈ l, M.Ready (c i) (A i) (B i)) :
    M.Ready (l.map c).sum (l.ten A) (fun z => l.ten fun i => B i z) := by
  induction l with
  | nil => exact M.one
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, List.ten_cons]
    exact (h i (.head _)).mul (ih fun _ hj => h _ (.tail _ hj))

theorem ten {s : Finset I} (h : ∀ i ∈ s, M.Ready (c i) (A i) (B i)) :
    M.Ready (∑ i ∈ s, c i) (s.ten A) (fun z => s.ten fun i => B i z) := by
  simpa using ten_list (l := s.toList) (fun i hi => h i (mem_toList.mp hi))

theorem ten_univ [Fintype I] (h : ∀ i, M.Ready (c i) (A i) (B i)) :
    M.Ready (∑ i, c i) (univ.ten A) (fun z => univ.ten fun i => B i z) :=
  ten (fun i _ => h i)

end Diag.Rig.Ready

namespace Realize.Pad

variable {P : Type} {I : Type} [Fintype I] {X : D.G.Ob}
variable (p : Pad G F L P)

@[expose] noncomputable def power (I : Type) [Fintype I] : Pack F L :=
  univ.ten fun _ : I => p.spectator

omit [FreeUl U] [D.Here] in
theorem form : D.Form p.spectator.tgt p.base := ⟨p.spectator.bundle,rfl⟩

omit [FreeUl U] in
theorem form_power (I : Type) [Fintype I] : D.Form (p.power I).tgt (p.base.word I) := by
  rw [power, Pack.tgt_ten]
  exact D.form_ten_univ fun _ => p.form

omit [FreeUl U] in
theorem base_power : (p.power I).base = p.base.word I := (p.form_power I).eta

variable {r : Realize G F L P}

omit [FreeUl U] in
theorem word_of_isH (hv : r.Valid X) {m : I → WaveMode G ι P}
    (hm : ∀ i, (m i).IsH) :
    p.word r X m = (p.power I).tgt * r.wordObj m := by
  rw [word, wordObj, power, Pack.tgt_ten]
  simp only [post_obj _ _ (hm _)]
  exact (Coh.isom_unzipTen_univ (fun _ => p.form) (fun i => hv.form (m i))).transport_eq

namespace Works
variable {p} {R : Distinguish X} (h : p.Works r M X R) (hv : r.Valid X)
include h

section
variable [Pack.Theory.{u}]

theorem nl_power : (p.power I).NL :=
  Pack.NL.ten_univ fun _ => h.spectator

include hv

theorem valid : (p.post r).Valid (p.base * X) where
  blank := h.spectator.mul hv.blank
  form
    | .blank => p.form.mul (hv.form .blank)
    | .H q => p.form.mul (hv.form (.H q))
    | .V q z => by
      obtain ⟨_,hr⟩ := h.ready q
      refine ⟨hr.bundle z,(hr.eta z).trans ?_⟩
      rw [Pack.base_mul, hv.blank_base]

variable (m : I → WaveMode G ι P)

theorem isom_word :
    D.Isom ((p.post r).wordObj m) (p.word r X m)
      (Ob.unzipTen univ (fun _ : I => p.base) (fun _ => X)) :=
  ((h.valid hv).form_word m).transport_isom (Ob.src_unzipTen ..) (Ob.iso_unzipTen ..)

theorem form_word : D.Form (p.word r X m) (p.base.word I * X.word I) :=
  (h.isom_word hv m).form_right (Ob.tgt_unzipTen ..)

theorem form_column (A : (X.word I).Col) :
    D.Form (p.column r m A) (p.base.word I * A.total) :=
  (h.form_word hv m).amp _

end

include hv
variable [BareTheory.{u}] [F.Here] [Shifted L] [Φ.Optimal] [Coh.ChartTheory]

theorem ready_columns (q : I → P) :
    ∃ c, ∀ A : (X.word I).Col,
      M.Ready c (p.power I * r.ampPack A (fun _ => .blank))
        (fun z => p.column r (fun i => .V (q i) z) A) := by
  choose c hc using fun i => h.ready (q i)
  have hr := Rig.Ready.ten_univ hc
  let blank : I → WaveMode G ι P := fun _ => .blank
  have hr' : M.Ready (∑ i, c i) (p.power I * r.wordPack blank)
      (fun z => p.word r X (fun i => .V (q i) z)) :=
    hr.of_isom (h.nl_power.mul (hv.wordPack_blank I))
      (Pack.Isom.unzipTen univ (fun _ => rfl) (fun _ => hv.blank_base))
      (fun z => D.chart_isom.mpr (h.isom_word hv (fun i => .V (q i) z)))
  refine ⟨_, fun A => (hr'.amp (A.tensorLeft (p.base.word I)) ?_).same
    (h.nl_power.mul (hv.ampPack_blank A)) (Pack.amp_tensorLeft (hv.wordPack_base _) p.base_power A)⟩
  rw [Pack.base_mul, base_power, hv.wordPack_base]

end Works
end Realize.Pad
end OAI.NumberTheory.BSD.RADCOM
