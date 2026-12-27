module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Table.System.Transfer

/-!
# Rank certificate by bit-packed ternary arithmetic
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Table

namespace System

structure Pack where
  pos : ℕ
  neg : ℕ

def Pack.read (a : Pack) (i : ℕ) : ZMod 3 :=
  (if a.pos.testBit i then 1 else 0) - (if a.neg.testBit i then 1 else 0)

def Pack.mask (a : Pack) := a.pos ^^^ a.neg

namespace Pack

instance : Zero Pack := ⟨⟨0,0⟩⟩
instance : Neg Pack := ⟨fun a => ⟨a.neg, a.pos⟩⟩

def plus (a b : Pack) : Pack :=
  let p := a.pos &&& a.mask
  let m := a.neg &&& a.mask
  let q := b.pos &&& b.mask
  let n := b.neg &&& b.mask
  ⟨(p ^^^ q) ||| (m &&& n), (m ^^^ n) ||| (p &&& q)⟩

instance : Add Pack := ⟨plus⟩

lemma read_add (a b : Pack) (i) : read (a+b) i = read a i + read b i := by
  change read (plus a b) _ = _
  simp only [read, plus, mask, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor]
  generalize a.pos.testBit i = p
  generalize a.neg.testBit i = m
  generalize b.pos.testBit i = q
  generalize b.neg.testBit i = n
  revert p m q n
  decide

lemma read_row (v : Slot → Pack) (j i : ℕ) :
    read (row v i) j = row (fun u => read (v u) j) i := by
  have t : Transfer (fun a b => read a j = b) v (fun u => read (v u) j) := by
    constructor
    · exact sub_self _
    · rintro a _ rfl; exact (neg_sub _ _).symm
    · rintro a _ b _ rfl rfl; exact read_add a b j
    · exact fun _ => rfl
  exact t.row_rel _

lemma pivot {a : Pack} {i j : ℕ} (h : a.mask % 2^(i+1) = 2^i) (hj : j ≤ i) :
    read a j ≠ 0 ↔ j = i := by
  have e : read a j ≠ 0 ↔ a.mask.testBit j = true := by
    rw [read, mask, Nat.testBit_xor]
    cases a.pos.testBit j <;> cases a.neg.testBit j <;> decide
  have t := congrArg (fun n => n.testBit j) h
  rw [e, eq_comm (a := j) (b := i)]
  simpa [Nat.testBit_mod_two_pow, Nat.testBit_two_pow, Nat.lt_succ_of_le hj] using
    (congrArg (· = true) t)

end Pack

/--
Data packed right-to-left in 194 blocks of 46 bits:
10 bits for row index; 14 positive and 14 negative flags for the
first 14 test vectors; then 8 bits indicating the (at most one)
other test vector to put a 1 in (one-based).
-/
def packed : ℕ :=
  0xbf0000000002e00000004012b0000040008d0000002004750000002029dc0401020754d000000756a0c0070080985b001001b015f005e0204c68c000c1d420c000a40d4d888804f88c00221092743000654030010731d498d90418644f10200476dde040801003380102004201c000401020c8a0140401613c001001228c9a3040048a1085ca6bc052222d0431a22030bea24172c09310020002328cc0080000446d002004032d844290e50701328d35cb02e6c7016260cc0001255942565cac4d444cd4062101200a198745a2200d631184394339b804000202a2c0100000038a40400004cf2714828c81aeec00000000f1050460423403d41181081fbc000000004094520a320d11abb8511e0868848a040011be000000034a9800160601b85249d0c0049248e0441cd355989d918075622b26404139188a19d3350001212a404c95acb0010051968881d14d53dc420ee11bcb9a220430d6230116b32054d54e00c05313724c528024acc560a2258e0000000010dae40000004162a010000135ec688815842c43104438e361064114980173f6210120640fb1083b845430a8905cb439b2a2c17044d1d44eec046687f14838d0b321f24c0243b8d94e00c042d6a150589062ef400000004e67150589043d44106636456a8000581844000001606058a500058186b2248c004f89f002448289742789581a042f00350020c756698981c043b1194948523f454c09c9583c1428d35cb68c4a52521488b3b6c8200c38ce5e41806022b4158288939000560a22023ae07f2c01651c0070880c261eb01113b3646c301e3581819bb8511e36860a6bc05019240116b3236c88024f24c1a723560283371ccc000e38526f01c220340c8314838d041713560283655e40540424457b020405e4196409a0100735764062b23fab041402243d0010500893febc1fcb0043e740e38c003dde80540424358b000c1d441c00284008c468f86390604091038e10444045b81c0f83d91ee00037c344a441c8e03d54c0c0041c49a7000581837ed800000001ead022441438159918989c7e48037ee004fd2c000009c7d4e001c0006614004710202568624054139da58901504393824c52803ecea01879043a6004c04453f174023006077820080007629300270000a94603e2e073bec8561a2202e2814828c83c098520a3207c1ce3583014f9ac5c1a8b089320020002581d800000089e7f1020042512180401028829d25606813d2ac414022432a100585013cdf44560424315f1114130674f200c6c805c1630272564758839410a45b640e5046146250010acb05700280608c46660ac4d444604249824113c63906086383000490a1093ca499d388a05e5a010009a4797001b00105d5e006002363df81091158248110200403961c0401028688a0a2491239a34353029067900a100236c64d242842499960484a9047e64a0182318c9c56500496367c20c350191aa105008964a90100122993c20000000672a581800059eb7000000067ec04140225a0b5a220560686e80000005a6c000000006e7040000001d2

def block (i : Slot) := packed >>> (46*i.val)

def pick (i : Slot) := block i % 1024

def probes (i : Slot) : Pack :=
  let b := block i
  let pos := (b >>> 10) % 2^14
  let neg := (b >>> 24) % 2^14
  let k := (b >>> 38) % 256
  ⟨pos + 2^k/2, neg⟩

def check (i : Slot) :=
  let r := pick i
  ((row probes r).mask % 2^(i.val+1) == 2^i.val) &&
  (row table r == if r = 0 then 1 else 0)

lemma checks : ∀ i : Fin 194, check i = true := by decide +kernel

public theorem exists_certificate : ∃ p v, Certificate p v := by
  have h (i : Slot) := checks i
  simp only [check, Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨pick, fun j i => (probes i).read j.val, ?_, fun i => (h i).2⟩
  intro i j hji
  rw [← Pack.read_row]
  exact (Pack.pivot (h i).1 hji).trans Fin.val_inj

end System
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Table
