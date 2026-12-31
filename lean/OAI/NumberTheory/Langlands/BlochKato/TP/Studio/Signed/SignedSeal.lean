module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Eligible
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.TestAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.SignedSource
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bar.Seal
import OAI.NumberTheory.Langlands.BlochKato.TP.GentleOps

/-!
# Seals from rectangles

This is the last base guard calculation directly on signed null rectangles.
It avoids working with any PP continuity outside saturations.

* A ticket determines a kernel `gate` in every signed null box, by testing
  (debits) after applying the ticket's mark fee to the box.
* The gate of a ticket is sandwiched: above any null box paying
  that ticket relative to the given one, below the saturation-zigzag
  at exact payment (`sandwich`).
* At true widths sufficiently high in the two displayed coordinates,
  sharpness (with the pulse catalog) compares three gates.
* Hence any eligible pair attains the uniform seal threshold.
* More simply, grip has a seal, even on unbounded seams.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Signed

section
variable {K : Type} [Group K] [TopologicalSpace K]
  [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {P : Packets K} {E : Point} {S : Signed P E} {i j : ℕ} {p : Seam K}
variable {c : Catalog (Profile K) (Pole K)}

lemma OK.le_seam_J (h : S.OK c) (ne : i ≠ j) (hp : 0 ≤ p)
    {d e} (hd : P.Null d) (he : P.Null e) (l : e ≤ d - seam i j p) :
    S.W e ≤ S.J i j p.Grip d := by
  have ll : seam i j p ≤ d - e := (le_sub_comm ..).mp l
  let u := d - e
  let q := u.read i j
  have hpos : 0 ≤ u := (seam_nonneg hp).trans ll
  have hq : q ∈ P.null := by
    unfold q
    rcases ne.lt_or_gt with a|a
    · rw [Twist.read_of_lt _ a]
      exact hd.sub he _
    · rw [Twist.read_of_gt _ a]
      exact P.flip (hd.sub he _)
  have pq : p ≤ q := by
    nth_rw 1 [← Twist.read_seam_self (P := Pole K) ne p]
    unfold q
    rcases ne.lt_or_gt with a|a
    · rw [Twist.read_of_lt _ a, Twist.read_of_lt _ a]
      exact ll.2 _
    · rw [Twist.read_of_gt _ a, Twist.read_of_gt _ a]
      exact Turn.turn_mono (ll.2 _)
  have pay : seam i j q ≤ u := by
    have s (r) : stitch r (u.2 r) ≤ u := by
      refine ⟨hpos.1, fun t => ?_⟩
      by_cases z : t = r
      · simp [z]
      · simpa [z] using hpos.2 t
    unfold q
    rcases ne.lt_or_gt with a|a
    · rw [seam_of_lt a, Twist.read_of_lt _ a]
      exact s _
    · rw [seam_of_gt a, Twist.read_of_gt _ a, turn_turn]
      exact s _
  have m := h.mono he (hd.sub (Packets.null_seam hq i j)) ((le_sub_comm ..).mpr pay)
  rw [h.subtract hd ne (hp.trans pq) hq] at m
  obtain ⟨m₁,m₂⟩ := S.le_J.mp m
  exact S.le_J.mpr ⟨m₁,fun x y t => m₂ x y (t.mono pq)⟩

public lemma OK.seal_grip (h : S.OK c) (hb : 0 ≤ S.t.w)
    (ne : i ≠ j) (hp : 0 ≤ p) {x y} (g : p.Grip x y) :
    S.bar.Seal S.W (mark i x) (mark j y) (seam i j p) := by
  refine ⟨0, fun r l n d hd _ => ?_⟩
  have nd : P.Null d := hd.1
  have nr : P.Null r := n
  have u := h.le_seam_J ne hp (nd.add nr) nd (by rwa [add_sub_assoc,le_add_iff_nonneg_right,sub_nonneg])
  rw [h.sat hb ((nd.add nr).sub (P.null_mark i x)), h.sat hb ((nd.add nr).sub (P.null_mark j y))]
  exact (S.le_J.mp u).2 x y g

/-- Gate kernel evaluated in a signed box. -/
def gate (S : Signed P E) (i j : ℕ) (A : EdgeFee K) (d) :=
  S.J i j (Reads A.1) (d - rect (Rectangular.duet i j A.2))

lemma gate_seam (h : S.OK c) (test : TestAPI K) (ne : i ≠ j)
    (hp : 0 ≤ p) {F : Profile K} (e : ∀ z, F z = p z) {d} (nd : P.Null d) :
    S.gate i j (F, 0) d = S.J i j p.Grip d := by
  have hc : HasCompactSupport p := by
    rw [← funext e]; exact F.hasCompactSupport
  have hb : ∃ T, p.InBox T := Seam.exists_box hc
  have f : F = p.profile hp hb := by ext; exact e _
  rw [f]
  simpa [gate] using test.signed h nd ne p hp hb

lemma gate_left (d) (a : Pole K) :
    S.gate i j (0, Pi.single false a) d = S.W (d - mark i a) := by
  simp [gate, Signed.J_zero, Rectangular.duet_def]
  rfl

lemma gate_right (d) (a : Pole K) :
    S.gate i j (0, Pi.single true a) d = S.W (d - mark j a) := by
  simp [gate, Signed.J_zero, Rectangular.duet_def]
  rfl
end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {P : Packets K} {E : Point} {S : Signed P E} {i j : ℕ} {R : Rates K}

section
omit [Stabilizers K] [SecondCountableTopology K] [HasContact K]

lemma sandwich {c} (h : S.OK c) (test : TestAPI K) (hb : 0 ≤ S.t.w) (ne : i ≠ j)
    {A a} (t : Ticket i j a A) {d} (nd : P.Null d) :
    (∀ e, P.Null e → e ≤ d - a → S.W e ≤ S.gate i j A d) ∧
    S.gate i j A d ≤ S.bar.sat S.W (d - a) := by
  cases t with
  | left _ =>
    rw [gate_left, h.sat hb (nd.sub (P.null_mark _ _))]
    exact ⟨fun _ n => h.mono n (nd.sub (P.null_mark _ _)), le_rfl⟩
  | right _ =>
    rw [gate_right, h.sat hb (nd.sub (P.null_mark _ _))]
    exact ⟨fun _ n => h.mono n (nd.sub (P.null_mark _ _)), le_rfl⟩
  | seam hp he _ =>
    rw [gate_seam h test ne hp he nd]
    exact ⟨fun _ n => h.le_seam_J ne hp nd n, h.J_sat nd ne hp⟩

lemma ticket_good {A : EdgeFee K} {a} (t : Ticket i j a A) : Gentle A.1 ∧ 0 ≤ a := by
  cases t with
  | left g => exact ⟨Gentle.zero, mark_nonneg.mpr g⟩
  | right g => exact ⟨Gentle.zero, mark_nonneg.mpr g⟩
  | seam g _ gg => exact ⟨gg, seam_nonneg g⟩

end

lemma move (d : Paint K) (A : EdgeFee K) (p : Bool → Pole K) :
    let X := S.slice d
    let b := -Rectangular.duet i j p
    R.catalog.pulse.z (X.plane i j b) A.1 (p - A.2) = S.gate i j A d := by
  dsimp only
  rw [Rectangular.plane_z, slice_J, map_sub (Rectangular.duet i j),
    ← add_sub_assoc, neg_add_cancel, zero_sub, map_neg, ← sub_eq_add_neg]
  rfl

lemma compare (h : S.OK R.catalog.pulse) (hb : 0 ≤ S.t.w) (ne : i ≠ j)
    {A B C r} (g : R.catalog.PulseGuard A B C r)
    (ha : Gentle A.1) (hd : Gentle B.1) (hc : Gentle C.1)
    {d} (n : P.Null d) (wx : 0 ≤ S.bed.w d)
    (wi : r < S.bed.w d i) (wj : r < S.bed.w d j) :
    S.gate i j C d ≤ S.gate i j A d ⊔ S.gate i j B d := by
  have f : ∀ k, ∃ x : Pole K, Pole.width x = S.bed.w d k := by
    intro k
    obtain ⟨x,_,_,e⟩ := (P.bar_ok _ hb).bed.fresh 0 _ le_rfl (wx k)
    exact ⟨x,e⟩
  obtain ⟨x,hx⟩ := f i
  obtain ⟨y,hy⟩ := f j
  let p : Bool → Pole K := fun t => if t then y else x
  let b := -Rectangular.duet i j p
  have wi0 : ((S.slice d).weight b).w i = 0 := by
    rw [Rectangular.weight_w]
    change S.bed.w d i + _ = _
    simp [b,Rectangular.duet_def,p,ne,hx]
  have wj0 : ((S.slice d).weight b).w j = 0 := by
    rw [Rectangular.weight_w]
    change S.bed.w d j + _ = _
    simp [b,Rectangular.duet_def,p,ne,hy]
  rw [← move (R := R) d C p, ← move (R := R) d A p, ← move (R := R) d B p]
  exact ((h.slice n).sharp ne b wi0 wj0).guard g ha hd hc (wi.trans_eq hx.symm) (wj.trans_eq hy.symm)

public lemma OK.seal (h : S.OK R.catalog.pulse) (test : TestAPI K) (hb : 0 ≤ S.t.w)
    {a b c} (el : Eligible a b c) :
    0 ≤ c ∧ S.bar.Seal S.W a b c := by
  obtain ⟨i,j,ne,A,B,C,ta,tb,tc,g⟩ := el
  obtain ⟨r,pg⟩ := g R
  have nc := (ticket_good tc).2
  let v := Finsupp.single i (r+1) + Finsupp.single j (r+1)
  refine ⟨nc, v, fun c' l n d hd hv => ?_⟩
  have nd : P.Null (d+c') := hd.1.add n
  have w : S.bed.w d ≤ S.bed.w (d+c') :=
    (P.bar_ok _ hb).bed.w_mono (le_add_of_nonneg_right (nc.trans l))
  have wi : r < v i := by simp [v,ne]
  have wj : r < v j := by simp [v,ne]
  exact ((sandwich h test hb ne tc nd).1 d hd.1 (by
      rwa [add_sub_assoc,le_add_iff_nonneg_right,sub_nonneg])).trans
    ((compare h hb ne pg (ticket_good ta).1 (ticket_good tb).1 (ticket_good tc).1 nd
       (fun k => (hd.2 k).trans (w k))
       (wi.trans_le ((hv i).trans (w i))) (wj.trans_le ((hv j).trans (w j)))).trans
      (sup_le_sup (sandwich h test hb ne ta nd).2 (sandwich h test hb ne tb nd).2))

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Signed
